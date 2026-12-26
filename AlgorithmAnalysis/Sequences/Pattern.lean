module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic

/-!
# Knuth–Morris–Pratt pattern search

The failure table records the longest proper border at each nonempty
pattern prefix. The scan reports exclusive end positions in increasing
order, including overlaps and all boundaries for an empty pattern.
Charges count explicit pattern-character comparisons. List indexing,
array operations, control tests and output construction are uncharged.
-/

@[expose] public section
namespace AlgorithmAnalysis.Pattern
variable {α : Type} [DecidableEq α]

inductive Comparison | character

def PrefixEnd (p t : List α) (k : ℕ) := k ≤ p.length ∧ (p.take k).IsSuffix t

def Best (p t : List α) (k : ℕ) :=
  PrefixEnd p t k ∧ ∀ j, PrefixEnd p t j → j ≤ k

def Border (p : List α) (i k : ℕ) :=
  k < i ∧ PrefixEnd p (p.take i) k ∧
    ∀ j, j < i → PrefixEnd p (p.take i) j → j ≤ k

def Valid (p : List α) (a : Array ℕ) :=
  a.size ≤ p.length ∧ ∀ i, i < a.size → Border p (i+1) (a[i]?.getD 0)

def link (a : Array ℕ) (q : ℕ) := a[q-1]?.getD 0

def advance (p : List α) (a : Array ℕ) (c : α) : ℕ → ℕ → Measured Comparison ℕ
 | 0, _ => .pure 0
 | h+1, q =>
   match p[q]? with
   | none => if q = 0 then .pure 0 else advance p a c h (link a q)
   | some x =>
     (Measured.mk (decide (x = c)) 1).bind fun eq =>
       if eq then .pure (q+1)
       else if q = 0 then .pure 0 else advance p a c h (link a q)

def extend (p : List α) : List α → Array ℕ → ℕ → Measured Comparison (Array ℕ)
 | [], a, _ => .pure a
 | c::cs, a, q =>
   (advance p a c (q+1) q).bind fun j => extend p cs (a.push j) j

def build (p : List α) :=
  if p = [] then Measured.pure (u := Comparison) #[] else extend p p.tail #[0] 0

def scan (p : List α) (a : Array ℕ) : List α → ℕ → ℕ → List ℕ → Measured Comparison (List ℕ)
 | [], _, _, acc => .pure acc.reverse
 | c::cs, i, q, acc =>
    (advance p a c (q+1) q).bind fun j =>
      scan p a cs (i+1) j (if j = p.length then (i+1)::acc else acc)

def kmp (p t : List α) :=
  (build p).bind fun a => scan p a t 0 0 (if p = [] then [0] else [])

def endsOn (p t : List α) :=
   (List.range (t.length+1)).filter fun i => decide (p.IsSuffix (t.take i))

/-- Restrict candidate lengths during failure-table construction to
keep the prefix itself out of the set of eligible borders. -/
def BestBelow (p t : List α) (limit q : ℕ) :=
  q < limit ∧ PrefixEnd p t q ∧ ∀ j, j < limit → PrefixEnd p t j → j ≤ q

section
variable {p t : List α} {a : Array ℕ} {q j : ℕ} {c : α}

omit [DecidableEq α] in
theorem prefix_succ_iff :
    PrefixEnd p (t ++ [c]) (j+1) ↔ PrefixEnd p t j ∧ p[j]? = some c := by
  constructor
  · rintro ⟨size, suffix⟩
    have lt : j < p.length := size
    rw [List.take_succ_eq_append_getElem lt,
      List.suffix_append_inj_of_length_eq (s₁ := [p[j]]) (s₂ := [c]) rfl] at suffix
    exact ⟨⟨Nat.le_of_lt lt, suffix.1⟩,
      List.getElem?_eq_some_iff.mpr ⟨lt, (List.cons.inj suffix.2).1⟩⟩
  · rintro ⟨⟨_, suffix⟩, hit⟩
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
    refine ⟨lt, ?_⟩
    rwa [List.take_succ_eq_append_getElem lt, eq, List.suffix_append_self_iff]

omit [DecidableEq α] in
theorem PrefixEnd.restrict (old : PrefixEnd p t q) (le : j ≤ q) :
    PrefixEnd p t j ↔ PrefixEnd p (p.take q) j := by
  constructor
  · rintro ⟨size, suffix⟩
    exact ⟨size, List.suffix_of_suffix_length_le suffix old.2
      (by simp only [List.length_take]; omega)⟩
  · rintro ⟨size, suffix⟩
    exact ⟨size, suffix.trans old.2⟩

omit [DecidableEq α] in
theorem Valid.border (valid : Valid p a) (pos : 0 < q) (bound : q ≤ a.size) :
    Border p q (link a q) := by
  have b := valid.2 (q-1) (by omega)
  rw [Nat.sub_add_cancel pos] at b
  exact b

theorem advance_miss (p : List α) (a : Array ℕ) (c : α) (h q : ℕ)
    (miss : p[q]? ≠ some c) :
    let z := advance p a c (h+1) q
    let tail := if q = 0 then Measured.pure 0 else advance p a c h (link a q)
    z.value = tail.value ∧ z.cost ≤ 1 + tail.cost := by
  cases lookup : p[q]? with
  | none => simp [advance, lookup]
  | some x =>
    have ne : x ≠ c := fun e => miss (lookup.trans (congrArg some e))
    simp [advance, lookup, Measured.bind, ne]

theorem advance_fuel (p : List α) (a : Array ℕ) (c : α) (h q : ℕ) :
    (advance p a c h q).cost ≤ h := by
  induction h generalizing q with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    by_cases hit : p[q]? = some c
    · simp [advance, hit, Measured.bind, Measured.pure]
    have cost := (advance_miss p a c h q hit).2
    by_cases bottom : q = 0
    · rw [ite_eq_left bottom] at cost
      simp only [Measured.pure] at cost
      omega
    rw [ite_eq_right bottom] at cost
    have := ih (link a q)
    omega

end

/-- The current match bounds all eligible candidates that can consume
the next character. A failed comparison decreases this bound by at
least one when the algorithm follows a failure link. -/
theorem advance_below (p t : List α) (c : α) (a : Array ℕ) (limit q h : ℕ)
    (valid : Valid p a) (old : PrefixEnd p t q) (small : q < limit)
    (eligible : ∀ j, j < limit → PrefixEnd p t j → p[j]? = some c → j ≤ q)
    (bound : q ≤ a.size) (fuel : q < h) :
    let z := advance p a c h q
    BestBelow p (t ++ [c]) (limit+1) z.value ∧ z.cost + z.value ≤ q + 2 := by
  induction h generalizing q with
  | zero => omega
  | succ h ih =>
    by_cases hit : p[q]? = some c
    · have eq : advance p a c (h+1) q = ⟨q+1, 1⟩ := by
        simp [advance, hit, Measured.bind, Measured.pure]
      rw [eq]
      refine ⟨⟨Nat.succ_lt_succ small, prefix_succ_iff.mpr ⟨old, hit⟩, ?_⟩, ?_⟩
      · rintro (_ | j) lt matchJ
        · exact Nat.zero_le _
        obtain ⟨prev, yes⟩ := prefix_succ_iff.mp matchJ
        exact Nat.succ_le_succ (eligible j (Nat.lt_of_succ_lt_succ lt) prev yes)
      · change 1 + (q+1) ≤ q + 2
        omega
    have lower (j : ℕ) (lt : j < limit) (prev : PrefixEnd p t j)
        (yes : p[j]? = some c) : j < q := by
      exact Nat.lt_of_le_of_ne (eligible _ lt prev yes) (by rintro rfl; contradiction)
    obtain ⟨val, cost⟩ := advance_miss p a c h q hit
    by_cases zero : q = 0
    · subst q
      simp only [ite_true, Measured.pure] at val cost
      dsimp only
      rw [val]
      refine ⟨⟨by omega, by simp [PrefixEnd], ?_⟩, by omega⟩
      rintro (_ | j) lt matchJ
      · exact Nat.le_refl _
      obtain ⟨prev, yes⟩ := prefix_succ_iff.mp matchJ
      exact False.elim ((Nat.not_lt_zero j) (lower j (by omega) prev yes))
    rw [ite_eq_right zero] at val cost
    obtain ⟨drop, matched, maximal⟩ := valid.border (Nat.pos_of_ne_zero zero) bound
    have matchLink := (old.restrict (Nat.le_of_lt drop)).mpr matched
    have covers (j : ℕ) (lt : j < limit) (prev : PrefixEnd p t j)
        (yes : p[j]? = some c) : j ≤ link a q := by
      have below := lower j lt prev yes
      exact maximal j below ((old.restrict (Nat.le_of_lt below)).mp prev)
    obtain ⟨best, paid⟩ := ih _ matchLink (by omega) covers (by omega) (by omega)
    dsimp only
    rw [val]
    exact ⟨best, by omega⟩

theorem advance_spec (p t : List α) (c : α) (a : Array ℕ) (q h : ℕ)
    (valid : Valid p a) (old : Best p t q) (bound : q ≤ a.size) (fuel : q < h) :
    let z := advance p a c h q
    Best p (t ++ [c]) z.value ∧ z.cost + z.value ≤ q + 2 := by
  obtain ⟨⟨_, matched, greatest⟩, paid⟩ := advance_below p t c a (p.length+1) q h
    valid old.1 (Nat.lt_succ_of_le old.1.1) (fun j _ prev _ => old.2 j prev) bound fuel
  exact ⟨⟨matched, fun j hj => greatest j (by have := hj.1; omega) hj⟩, paid⟩

omit [DecidableEq α] in
theorem Valid.push {p : List α} {a : Array ℕ} {k : ℕ} (valid : Valid p a)
    (room : a.size < p.length) (next : Border p (a.size+1) k) :
    Valid p (a.push k) := by
  constructor
  · rwa [Array.size_push]
  intro i hi
  rw [Array.size_push] at hi
  rw [Array.getElem?_push]
  by_cases last : i = a.size
  · subst i
    simpa using next
  rw [ite_eq_right last]
  exact valid.2 i (by omega)

/-- The initial border length pays for fallbacks incurred while
processing the rest of the pattern. -/
theorem extend_spec (p cs : List α) (a : Array ℕ) (q : ℕ)
    (valid : Valid p a) (old : Border p a.size q) (suffix : p.drop a.size = cs) :
    let z := extend p cs a q
    Valid p z.value ∧ z.value.size = p.length ∧ z.cost ≤ q + 2*cs.length - 1 := by
  induction cs generalizing a q with
  | nil =>
    have eq := Nat.le_antisymm valid.1 (List.drop_eq_nil_iff.mp suffix)
    exact ⟨valid, eq, Nat.zero_le _⟩
  | cons c cs ih =>
    have room : a.size < p.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt no)] at suffix
      contradiction
    obtain ⟨letter, rest⟩ := List.cons.inj ((List.drop_eq_getElem_cons room).symm.trans suffix)
    let z := advance p a c (q+1) q
    obtain ⟨next, paid⟩ := advance_below p (p.take a.size) c a a.size q (q+1)
      valid old.2.1 old.1 (fun j lt prev _ => old.2.2 j lt prev)
      (Nat.le_of_lt old.1) (Nat.lt_succ_self _)
    have border : Border p (a.size+1) z.value := by
      unfold Border
      rw [List.take_succ_eq_append_getElem room, letter]
      exact next
    obtain ⟨final, size, cost⟩ := ih (a.push z.value) z.value
      (valid.push room border) (by rwa [Array.size_push]) (by rwa [Array.size_push])
    rw [extend]
    refine ⟨final, size, ?_⟩
    change z.cost + (extend p cs (a.push z.value) z.value).cost ≤ _
    change z.cost + z.value ≤ q + 2 at paid
    have finalStep : z.cost ≤ q+1 := advance_fuel ..
    rw [List.length_cons]
    omega

theorem build_bound (p : List α) :
    let z := build p
    Valid p z.value ∧ z.value.size = p.length ∧ z.cost ≤ 2*(p.length-1)-1 := by
  by_cases empty : p = []
  · subst p
    simp [build, Measured.pure, Valid]
  have pos := List.length_pos_of_ne_nil empty
  have first : Border p 1 0 := by
    refine ⟨Nat.zero_lt_one, by simp [PrefixEnd], ?_⟩
    exact fun j lt _ => by omega
  have init : Valid p #[0] := by
    refine ⟨pos, ?_⟩
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact first
  have result := extend_spec p p.tail #[0] 0 init first (by exact List.drop_one)
  simpa [build, empty] using result

theorem build_spec (p : List α) :
    let z := build p
    Valid p z.value ∧ z.value.size = p.length ∧ z.cost ≤ 2*(p.length-1) := by
  obtain ⟨valid, size, cost⟩ := build_bound p
  exact ⟨valid, size, Nat.le_trans cost (Nat.sub_le _ _)⟩

omit [DecidableEq α] in
theorem Best.full_iff {p t : List α} {q : ℕ} (best : Best p t q) :
    q = p.length ↔ p.IsSuffix t := by
  constructor
  · rintro rfl
    simpa using best.1.2
  · intro seen
    exact Nat.le_antisymm best.1.1
      (best.2 p.length ⟨Nat.le_refl _, by simpa using seen⟩)

omit [DecidableEq α] in
theorem best_nil (p : List α) : Best p [] 0 := by
  refine ⟨by simp [PrefixEnd], ?_⟩
  rintro j ⟨size, suffix⟩
  have bound := suffix.length_le
  simp only [List.length_take, List.length_nil] at bound
  omega

theorem endsOn_nil (p : List α) :
    endsOn p [] = if p = [] then [0] else [] := by
  by_cases empty : p = [] <;> simp [endsOn, List.range_succ, List.filter, empty]

theorem endsOn_append (p t : List α) (c : α) :
    endsOn p (t ++ [c]) =
      endsOn p t ++ (if p.IsSuffix (t ++ [c]) then [t.length+1] else []) := by
  have same : ((List.range (t.length+1)).filter fun i =>
      decide (p.IsSuffix ((t ++ [c]).take i))) = endsOn p t := by
    apply List.filter_congr
    intro i hi
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  have size : (t ++ [c]).length = t.length + 1 := by simp
  have full : (t ++ [c]).take (t.length+1) = t ++ [c] := by rw [← size, List.take_length]
  unfold endsOn
  rw [size, List.range_succ, List.filter_append, same]
  by_cases hit : p.IsSuffix (t ++ [c]) <;> simp [List.filter, full, endsOn, hit]

theorem scan_from (p t cs : List α) (a : Array ℕ) (q : ℕ) (acc : List ℕ)
    (valid : Valid p a) (size : a.size = p.length) (old : Best p t q)
    (seen : acc.reverse = endsOn p t) :
    (scan p a cs t.length q acc).Ensures (q+2*cs.length-1)
      (fun out => out = endsOn p (t ++ cs)) := by
  induction cs generalizing t q acc with
  | nil => exact ⟨Nat.zero_le _, by simpa [scan, Measured.pure] using seen⟩
  | cons c cs ih =>
    let z := advance p a c (q+1) q
    let next := if z.value = p.length then (t.length+1) :: acc else acc
    obtain ⟨best, paid⟩ := advance_spec p t c a q (q+1) valid old
      (by rw [size]; exact old.1.1) (Nat.lt_succ_self _)
    have full : z.value = p.length ↔ p.IsSuffix (t ++ [c]) := best.full_iff
    have recorded : next.reverse = endsOn p (t ++ [c]) := by
      simp only [endsOn_append, ← full]
      by_cases hit : z.value = p.length <;> simp [next, hit, seen]
    have tail := ih (t ++ [c]) z.value next best recorded
    rw [show (t ++ [c]).length = t.length + 1 by simp, List.append_assoc] at tail
    rw [scan]
    refine ⟨?_, tail.2⟩
    change z.cost + (scan p a cs (t.length+1) z.value next).cost ≤ _
    change z.cost + z.value ≤ q + 2 at paid
    have finalStep : z.cost ≤ q+1 := advance_fuel ..
    have rest := tail.1
    rw [List.length_cons]
    omega

theorem scan_bound (p t : List α) (a : Array ℕ) (valid : Valid p a) (size : a.size = p.length) :
    (scan p a t 0 0 (if p = [] then [0] else [])).Ensures (2*t.length-1)
      (fun out => out = endsOn p t) := by
  simpa using scan_from p [] t a 0 (if p = [] then [0] else []) valid size
    (best_nil p) (by rw [endsOn_nil]; split <;> rfl)

theorem scan_spec (p t : List α) (a : Array ℕ) (valid : Valid p a) (size : a.size = p.length) :
    (scan p a t 0 0 (if p = [] then [0] else [])).Ensures (2*t.length)
      (fun out => out = endsOn p t) := by
  exact (scan_bound p t a valid size).weaken (Nat.sub_le _ _) (fun _ h => h)

theorem kmp_bound (p t : List α) :
    (kmp p t).Ensures ((2*(p.length-1)-1) + (2*t.length-1))
      (fun out => out = endsOn p t) := by
  obtain ⟨valid, size, cost⟩ := build_bound p
  have search := scan_bound p t _ valid size
  exact ⟨Nat.add_le_add cost search.1, search.2⟩

theorem kmp_spec (p t : List α) :
    (kmp p t).Ensures (2*(p.length-1) + 2*t.length)
      (fun out => out = endsOn p t) := by
  obtain ⟨valid, size, cost⟩ := build_spec p
  have search := scan_spec p t _ valid size
  exact ⟨Nat.add_le_add cost search.1, search.2⟩

theorem kmp_iff (p t : List α) (i : ℕ) :
    i ∈ (kmp p t).value ↔ i ≤ t.length ∧ p.IsSuffix (t.take i) := by
  rw [(kmp_spec p t).2]
  simp [endsOn, Nat.lt_succ_iff]

section Sharp

variable {m q : ℕ}

omit [DecidableEq α] in
theorem repeated_lookup (x y : α) (lt : q < m) :
    (List.replicate m x ++ [y])[q]? = some x := by
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_replicate, ite_eq_left lt]

/-- A final mismatch after a constant prefix compares against every
successive border and against the first pattern character. -/
theorem repeated_miss (x y : α) (ne : x ≠ y) (a : Array ℕ) (entries : ∀ j < a.size, a[j]? = some j)
    (bound : q ≤ a.size) (lt : q < m) :
    (advance (List.replicate m x ++ [y]) a y (q+1) q).cost = q+1 := by
  induction q with
  | zero =>
    rw [advance, repeated_lookup x y lt]
    simp [Measured.bind, Measured.pure, ne]
  | succ q ih =>
    have failure : link a (q+1) = q := by simp [link, entries q (by omega)]
    rw [advance, repeated_lookup x y lt]
    simp [Measured.bind, failure, ne]
    rw [ih (by omega) (by omega), Nat.add_comm]

theorem repeated_extend (x y : α) (ne : x ≠ y) (k : ℕ) (a : Array ℕ) (entries : ∀ j < a.size, a[j]? = some j)
    (pos : 0 < a.size) (size : a.size + k = m) :
    let z := extend (List.replicate m x ++ [y]) (List.replicate k x ++ [y])
      a (a.size-1)
    z.cost = m+k ∧ ∀ j < m, z.value[j]? = some j := by
  induction k generalizing a with
  | zero =>
    have cost := repeated_miss x y ne (q := a.size-1) (m := m) a entries (by omega) (by omega)
    simp only [List.replicate_zero, List.nil_append, extend, Measured.bind, Measured.pure, cost]
    refine ⟨by omega, ?_⟩
    intro j lt
    rw [Array.getElem?_push]
    split
    · omega
    · exact entries j (by omega)
  | succ k ih =>
    have hit := repeated_lookup x y (q := a.size-1) (m := m) (by omega)
    have step : advance (List.replicate m x ++ [y]) a x
        (a.size-1+1) (a.size-1) = ⟨a.size, 1⟩ := by
      rw [advance, hit]
      simp [Measured.bind, Measured.pure, Nat.sub_add_cancel pos]
    have pushed : ∀ j < (a.push a.size).size, (a.push a.size)[j]? = some j := by
      intro j lt
      rw [Array.size_push] at lt
      rw [Array.getElem?_push]
      split
      · next eq => rw [eq]
      · exact entries j (by omega)
    have rest := ih _ pushed (by simp) (by rw [Array.size_push]; omega)
    rw [Array.size_push, Nat.add_sub_cancel] at rest
    rw [List.replicate_succ (n := k), List.cons_append, extend, step]
    simp only [Measured.bind]
    exact ⟨by have := rest.1; omega, rest.2⟩

/-- A run of equal characters followed by a different final character
attains the failure-table comparison bound. -/
theorem build_constant (x y : α) (ne : x ≠ y) (n : ℕ) :
    let z := build (List.replicate n x ++ [y])
    z.cost = 2*n-1 ∧ ∀ j < n, z.value[j]? = some j := by
  cases n with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ n =>
    have entries : ∀ j < (#[0] : Array ℕ).size, (#[0] : Array ℕ)[j]? = some j := by
      intro j lt
      change j < 1 at lt
      obtain rfl : j = 0 := by omega
      rfl
    have cost := repeated_extend x y ne (m := n+1) n #[0] entries (by decide)
      (show 1 + n = n+1 from Nat.add_comm _ _)
    exact ⟨cost.1.trans (by omega), cost.2⟩

theorem build_sharp (n : ℕ) :
    (build (List.replicate n true ++ [false])).cost = 2*n-1 :=
  (build_constant true false (by decide) n).1

theorem repeated_scan (n i : ℕ) :
    (scan [true, false] #[0, 0] (List.replicate n true) i 1 []).cost = 2*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change 2 + (scan [true, false] #[0, 0] (List.replicate n true) (i+1) 1 []).cost = _
    rw [ih]
    omega

/-- After the first character each step fails at the second position
and succeeds at the first. -/
theorem scan_sharp (n : ℕ) :
    (scan [true, false] (build [true, false]).value (List.replicate n true) 0 0 []).cost =
      2*n-1 := by
  cases n with
  | zero => rfl
  | succ n =>
    change 1 + (scan [true, false] #[0, 0] (List.replicate n true) 1 1 []).cost = _
    rw [repeated_scan]
    omega

/-- The build and scan bounds are attained together by the pattern
`[true, false]` on a constant text. -/
theorem kmp_sharp (n : ℕ) :
    (kmp [true, false] (List.replicate n true)).cost = 1 + (2*n-1) := by
  change 1 + (scan [true, false] (build [true, false]).value
    (List.replicate n true) 0 0 []).cost = _
  rw [scan_sharp]

omit [DecidableEq α] in
private theorem final_lookup (x y : α) (m : ℕ) :
    (List.replicate m x ++ [y])[m]? = some y := by
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem miss_all (x y z : α) (xz : x ≠ z) (yz : y ≠ z)
    (a : Array ℕ) (entries : ∀ j < m, a[j]? = some j) (bound : q ≤ m) :
    (advance (List.replicate m x ++ [y]) a z (q+1) q).cost = q+1 := by
  have miss : ∀ i ≤ m, (advance (List.replicate m x ++ [y]) a z (i+1) i).cost =
      if i = 0 then 1
      else 1 + (advance (List.replicate m x ++ [y]) a z i (i-1)).cost := by
    intro i hi
    have prev : i ≠ 0 → link a i = i-1 := by
      intro pos
      simp [link, entries (i-1) (by omega)]
    rw [advance]
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · rw [repeated_lookup x y lt]
      by_cases h : i = 0 <;> simp [Measured.bind, Measured.pure, xz, h, prev]
    · rw [final_lookup]
      by_cases h : i = 0 <;> simp [Measured.bind, Measured.pure, yz, h, prev]
  induction q with
  | zero => rw [miss _ bound]; rfl
  | succ q ih =>
    rw [miss _ bound, ite_eq_right (by omega), Nat.add_sub_cancel, ih (by omega)]
    omega

private theorem advance_repeat (x y : α) (xy : x ≠ y) (pos : 0 < m)
    (a : Array ℕ) (entries : ∀ j < m, a[j]? = some j) (bound : q ≤ m) :
    let r := advance (List.replicate m x ++ [y]) a x (q+1) q
    r.cost + r.value = q+2 ∧ r.value ≤ m := by
  rw [advance]
  rcases Nat.lt_or_eq_of_le bound with lt|rfl
  · rw [repeated_lookup x y lt]
    simp [Measured.bind, Measured.pure]
    omega
  · cases q with
    | zero => omega
    | succ q =>
      have prev : link a (q+1) = q := by simp [link, entries q (by omega)]
      rw [final_lookup]
      simp [Measured.bind, Measured.pure, Ne.symm xy, prev, advance,
        repeated_lookup x y (Nat.lt_succ_self q)]
      omega

private theorem constant_scan (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pos : 0 < m) (a : Array ℕ) (entries : ∀ j < m, a[j]? = some j)
    (n i : ℕ) (acc : List ℕ) (bound : q ≤ m) :
    (scan (List.replicate m x ++ [y]) a (List.replicate n x ++ [z]) i q acc).cost =
      q + 2*n + 1 := by
  induction n generalizing i q acc with
  | zero =>
    simp [scan, Measured.bind, Measured.pure, miss_all x y z xz yz a entries bound]
  | succ n ih =>
    have step := advance_repeat x y xy pos a entries bound
    rw [List.replicate_succ, List.cons_append, scan]
    simp only [Measured.bind, ih (i+1) _ step.2]
    have := step.1
    omega

/-- The failure table and scan attain their bounds together at each
pattern length at least two and each positive text length. -/
theorem kmp_joint (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (m n : ℕ) (pos : 0 < m) :
    (kmp (List.replicate m x ++ [y]) (List.replicate n x ++ [z])).cost =
      (2*m-1) + (2*n+1) := by
  have tab := build_constant x y xy m
  simp only [kmp, Measured.bind, tab.1, constant_scan x y z xy xz yz pos _ tab.2 n 0 _
    (Nat.zero_le m), Nat.zero_add]

theorem kmp_empty (t : List α) : (kmp [] t).cost = 0 := by
  have aux (cs : List α) (i : ℕ) (acc : List ℕ) :
      (scan [] #[] cs i 0 acc).cost = 0 := by
    induction cs generalizing i acc with
    | nil => rfl
    | cons c cs ih => simp [scan, advance, Measured.bind, Measured.pure, ih]
  simp [kmp, build, Measured.bind, Measured.pure, aux]

theorem kmp_single (x : α) (t : List α) : (kmp [x] t).cost = t.length := by
  have aux (cs : List α) (i q : ℕ) (acc : List ℕ) (hq : q ≤ 1) :
      (scan [x] #[0] cs i q acc).cost = cs.length := by
    induction cs generalizing i q acc with
    | nil => rfl
    | cons c cs ih =>
      have step : advance [x] #[0] c (q+1) q = ⟨if x = c then 1 else 0, 1⟩ := by
        rcases Nat.lt_or_eq_of_le hq with h|rfl
        · obtain rfl : q = 0 := by omega
          by_cases e : x = c <;> simp [advance, Measured.bind, Measured.pure, e]
        · by_cases e : x = c <;> simp [advance, link, Measured.bind, Measured.pure, e]
      rw [scan, step]
      simp only [Measured.bind, ih (i+1) (if x = c then 1 else 0) _ (by split <;> decide), List.length_cons,
        Nat.add_comm 1]
  simpa [kmp, build, extend, Measured.bind, Measured.pure] using aux t 0 0 [] (by decide)

/-- Maximum comparison count at fixed lengths over alphabets
containing at least three distinct symbols. -/
def worst (m n : ℕ) :=
  if m = 0 then 0 else if m = 1 then n else 2*(m-1)-1 + (2*n-1)

theorem kmp_worst_le (p t : List α) :
    (kmp p t).cost ≤ worst p.length t.length := by
  match p with
  | [] => rw [kmp_empty]; exact Nat.zero_le _
  | [x] => rw [kmp_single]; exact Nat.le_refl _
  | x::y::l =>
    simpa [worst] using (kmp_bound (x::y::l) t).1

theorem kmp_worst_attained (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (m n : ℕ) :
    ∃ p t : List α, p.length = m ∧ t.length = n ∧ (kmp p t).cost = worst m n := by
  match m, n with
  | 0, n => exact ⟨[], List.replicate n x, rfl, List.length_replicate, kmp_empty _⟩
  | 1, n =>
    refine ⟨[x], List.replicate n x, rfl, List.length_replicate, ?_⟩
    rw [kmp_single, List.length_replicate]
    rfl
  | m+2, 0 =>
    refine ⟨List.replicate (m+1) x ++ [y], [], by simp, rfl, ?_⟩
    simp [kmp, Measured.bind, scan, Measured.pure, (build_constant x y xy (m+1)).1, worst]
  | m+2, n+1 =>
    refine ⟨List.replicate (m+1) x ++ [y], List.replicate n x ++ [z], by simp, by simp, ?_⟩
    rw [kmp_joint x y z xy xz yz _ _ (by omega)]
    simp [worst]
    omega

end Sharp
end AlgorithmAnalysis.Pattern
