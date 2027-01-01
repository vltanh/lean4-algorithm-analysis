module
public import AlgorithmAnalysis.Sequences.Pattern

/-!
# First occurrence by testing alignments

A search policy chooses the order of character comparisons and a positive
shift after each mismatch. Its proof must rule out all skipped starts.
Left-to-right testing shifts one position. Boyer–Moore tests from the right
and uses a table of last occurrences for its bad-character shift.
-/

@[expose] public section
namespace AlgorithmAnalysis.Substring
open Measured Pattern
variable {α : Type}

def Occurs (p t : Array α) (i : ℕ) :=
  i + p.size ≤ t.size ∧ ∀ j < p.size, p[j]? = t[i+j]?

theorem occurs_iff (p t : Array α) (i : ℕ) :
    Occurs p t i ↔ i ≤ t.size ∧ p.toList <+: t.toList.drop i := by
  constructor
  · rintro ⟨bound,h⟩
    refine ⟨by omega, List.prefix_iff_eq_take.mpr (List.ext_getElem? ?_)⟩
    intro j
    rw [List.getElem?_take, List.getElem?_drop, Array.length_toList, Array.getElem?_toList,
      Array.getElem?_toList]
    split
    · exact h j (by omega)
    · exact Array.getElem?_eq_none (by omega)
  · rintro ⟨start,h⟩
    have len := h.length_le
    simp at len
    refine ⟨by omega, ?_⟩
    intro j hj
    have atJ := congrArg (fun a : List α => a[j]?) (List.prefix_iff_eq_take.mp h)
    simpa [List.getElem?_take, hj] using atJ

def First (p t : Array α) (start : ℕ) : Option ℕ → Prop
  | none => ∀ j, start ≤ j → ¬ Occurs p t j
  | some i => start ≤ i ∧ Occurs p t i ∧ ∀ j, start ≤ j → j < i → ¬ Occurs p t j

/-- Position `order (k-1)` is inspected first. A failure returns its pattern index. -/
def inspect [DecidableEq α] (p t : Array α) (i : ℕ) (order : ℕ → ℕ) :
    ℕ → Measured Comparison (Option ℕ)
  | 0 => Measured.pure none
  | k + 1 => (pay Comparison 1).bind fun _ =>
    let j := order k
    if p[j]? = t[i+j]? then inspect p t i order k else Measured.pure (some j)

def Report (p t : Array α) (i : ℕ) (order : ℕ → ℕ) (k : ℕ) : Option ℕ → Prop
  | none => ∀ a < k, p[order a]? = t[i + order a]?
  | some j => (∃ a < k, order a = j) ∧ p[j]? ≠ t[i+j]?

theorem inspect_spec [DecidableEq α] (p t : Array α) (i : ℕ) (order : ℕ → ℕ) (k : ℕ) :
    (inspect p t i order k).cost ≤ k ∧ Report p t i order k (inspect p t i order k).value := by
  induction k with
  | zero => exact ⟨Nat.le_refl _, by intro a h; omega⟩
  | succ k ih =>
    rw [inspect]
    by_cases h : p[order k]? = t[i+order k]?
    · simp only [Measured.bind, pay, ite_eq_left h]
      refine ⟨by omega,?_⟩
      obtain ⟨_,valid⟩ := ih
      cases eq : (inspect p t i order k).value with
      | none =>
        rw [eq] at valid
        intro a ha
        rcases Nat.eq_or_lt_of_le (show a ≤ k by omega) with rfl | lt
        · exact h
        · exact valid a lt
      | some j =>
        rw [eq] at valid
        obtain ⟨⟨a,ha,ea⟩,miss⟩ := valid
        exact ⟨⟨a,by omega,ea⟩,miss⟩
    · simp only [Measured.bind, pay, ite_eq_right h, Measured.pure]
      exact ⟨by omega, ⟨k,by omega,rfl⟩,h⟩

structure Safe (p t : Array α) (order : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) : Prop where
  inside : ∀ a < p.size, order a < p.size
  covers : ∀ j < p.size, ∃ a < p.size, order a = j
  skip : ∀ i j, i + p.size ≤ t.size → j < p.size → p[j]? ≠ t[i+j]? →
    0 < shift i j ∧ ∀ u, i ≤ u → u < i + shift i j → ¬ Occurs p t u

/-- `left` counts remaining candidate starts. -/
def go [DecidableEq α] (p t : Array α) (order : ℕ → ℕ) (shift : ℕ → ℕ → ℕ)
    (i left : ℕ) : Measured Comparison (Option ℕ) :=
  if left = 0 then Measured.pure none else
    (inspect p t i order p.size).bind fun
      | none => Measured.pure (some i)
      | some j =>
        let d := max 1 (shift i j)
        go p t order shift (i+d) (left-d)
termination_by left
decreasing_by omega

variable {p t : Array α} {order : ℕ → ℕ} {shift : ℕ → ℕ → ℕ}

theorem First.widen {i k : ℕ} {ans : Option ℕ} (found : First p t k ans)
    (h : i ≤ k) (skip : ∀ j, i ≤ j → j < k → ¬ Occurs p t j) :
    First p t i ans := by
  cases ans with
  | none =>
    intro j hj
    by_cases lt : j < k
    · exact skip j hj lt
    exact found j (by omega)
  | some u =>
    obtain ⟨le,hit,early⟩ := found
    refine ⟨by omega, hit, ?_⟩
    intro j hj he
    by_cases lt : j < k
    · exact skip j hj lt
    exact early j (by omega) he

theorem Safe.go_spec [DecidableEq α] (ok : Safe p t order shift)
    (i left : ℕ) (len : left = t.size + 1 - p.size - i) :
    (go p t order shift i left).Ensures (left * p.size) (First p t i) := by
  rw [go]
  split
  · refine ⟨Nat.zero_le _, ?_⟩
    intro j hj occ
    have := occ.1
    omega
  · have fits : i + p.size ≤ t.size := by omega
    obtain ⟨cost, report⟩ := inspect_spec p t i order p.size
    simp only [Ensures, Measured.bind]
    cases e : (inspect p t i order p.size).value with
    | none =>
      rw [e] at report
      have b := Nat.mul_le_mul_right p.size (show 1 ≤ left by omega)
      rw [Nat.one_mul] at b
      refine ⟨by simp only [Measured.pure]; omega, Nat.le_refl _, ⟨fits,?_⟩, by intros; omega⟩
      intro j hj
      obtain ⟨a,ha,rfl⟩ := ok.covers j hj
      exact report a ha
    | some j =>
      rw [e] at report
      obtain ⟨⟨a, ha, eq⟩, miss⟩ := report
      obtain ⟨pos, skip⟩ := ok.skip i j fits (eq ▸ ok.inside a ha) miss
      obtain ⟨c, found⟩ := ok.go_spec (i + shift i j) (left - shift i j) (by omega)
      simp only [Nat.max_eq_right pos]
      have b := Nat.mul_le_mul_right p.size (show 1 + (left - shift i j) ≤ left by omega)
      rw [Nat.add_mul, Nat.one_mul] at b
      exact ⟨Nat.le_trans (Nat.add_le_add cost c) b, found.widen (by omega) skip⟩
termination_by left
decreasing_by omega

def search [DecidableEq α] (p t : Array α) (order : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) :=
  go p t order shift 0 (t.size + 1 - p.size)

theorem Safe.search_spec [DecidableEq α] (ok : Safe p t order shift) :
    (search p t order shift).Ensures ((t.size + 1 - p.size) * p.size) (First p t 0) :=
  ok.go_spec _ _ rfl

def naive [DecidableEq α] (p t : Array α) :=
  search p t (fun k => p.size - 1 - k) (fun _ _ => 1)

theorem naive_spec [DecidableEq α] (p t : Array α) :
    (naive p t).Ensures ((t.size + 1 - p.size) * p.size) (First p t 0) := by
  apply Safe.search_spec
  refine ⟨by intros; omega, ?_, ?_⟩
  · intro j hj
    exact ⟨p.size - 1 - j, by omega, by omega⟩
  · intro i j _ hj miss
    refine ⟨by decide, ?_⟩
    intro u le lt occ
    obtain rfl : i = u := by omega
    exact miss (occ.2 j hj)

variable {r : ℕ}
inductive Write where | table

/-- Zero denotes absence. Other entries store one plus the rightmost index. -/
structure Last (pat : Array (Fin r)) (n : ℕ) (v : Vector ℕ r) : Prop where
  bounded : ∀ c : Fin r, v[c.val] ≤ n
  seen : ∀ c : Fin r, 0 < v[c.val] → pat[v[c.val] - 1]? = some c
  covers : ∀ j < n, ∀ c : Fin r, pat[j]? = some c → j+1 ≤ v[c.val]

def fill (pat : Array (Fin r)) : ℕ → Measured Write (Vector ℕ r)
  | 0 => ⟨Vector.replicate r 0, r⟩
  | n+1 => (fill pat n).bind fun v =>
    if h : n < pat.size then tick Write (v.set pat[n].val (n+1)) else Measured.pure v

theorem fill_spec (pat : Array (Fin r)) (n : ℕ) (hn : n ≤ pat.size) :
    Last pat n (fill pat n).value ∧ (fill pat n).cost = r + n := by
  induction n with
  | zero => exact ⟨⟨by simp [fill], by simp [fill], by simp⟩, rfl⟩
  | succ n ih =>
    obtain ⟨valid, cost⟩ := ih (by omega)
    have h : n < pat.size := hn
    have eq : (fill pat (n+1)).value = (fill pat n).value.set pat[n].val (n+1) := by
      simp [fill, Measured.bind, tick, h]
    rw [eq]
    refine ⟨⟨?_,?_,?_⟩, by simp [fill, Measured.bind, tick, cost, h, Nat.add_assoc]⟩
    · intro c
      rw [Vector.getElem_set]
      have := valid.bounded c
      split <;> omega
    · intro c
      rw [Vector.getElem_set]
      split
      next e =>
        intro _
        rw [Nat.add_sub_cancel, Array.getElem?_eq_getElem h, Fin.ext e]
      next => exact valid.seen _
    · intro j hj c e
      rw [Vector.getElem_set]
      split
      · omega
      next ne =>
        apply valid.covers j _ c e
        by_contra bad
        obtain rfl : n = j := by omega
        rw [Array.getElem?_eq_getElem h] at e
        exact ne (congrArg Fin.val (Option.some.inj e))

def prepare (pat : Array (Fin r)) := fill pat pat.size

theorem prepare_spec (pat : Array (Fin r)) :
    Last pat pat.size (prepare pat).value ∧ (prepare pat).cost = r + pat.size :=
  fill_spec pat _ (Nat.le_refl _)

def badCharacter (v : Vector ℕ r) (text : Array (Fin r)) (i j : ℕ) : ℕ :=
  match text[i+j]? with
  | none => 1
  | some c => max 1 (j+1 - v[c.val])

theorem Last.safe {pat : Array (Fin r)} {v : Vector ℕ r} (ok : Last pat pat.size v)
    (text : Array (Fin r)) : Safe pat text id (badCharacter v text) := by
  refine ⟨fun _ h => h, fun j hj => ⟨j,hj,rfl⟩,?_⟩
  intro i j fit hj miss
  have h : i+j < text.size := by omega
  simp only [badCharacter, Array.getElem?_eq_getElem h]
  refine ⟨by omega,?_⟩
  intro u le lt occ
  by_cases e : i = u
  · subst u
    exact miss (occ.2 j hj)
  have aligned := occ.2 (i+j-u) (by omega)
  rw [show u + (i+j-u) = i+j by omega, Array.getElem?_eq_getElem h] at aligned
  have := ok.covers _ (by omega) _ aligned
  omega

def boyerMoore (pat text : Array (Fin r)) :=
  search pat text id (badCharacter (prepare pat).value text)

theorem boyerMoore_spec (pat text : Array (Fin r)) :
    (boyerMoore pat text).Ensures ((text.size + 1 - pat.size) * pat.size) (First pat text 0) :=
  ((prepare_spec pat).1.safe text).search_spec

def Disjoint (pat text : Array (Fin r)) := ∀ c ∈ text, c ∉ pat

private theorem disjoint_go {pat text : Array (Fin r)} (h : Disjoint pat text)
    (pos : 0 < pat.size) (i left : ℕ) (len : left = text.size + 1 - pat.size - i) :
    (go pat text id (badCharacter (prepare pat).value text) i left).cost =
      (text.size - i) / pat.size := by
  rw [go]
  split
  · rw [Nat.div_eq_of_lt (by omega)]
    rfl
  · let j := pat.size - 1
    have m : pat.size = j + 1 := by unfold j; omega
    have hj : j < pat.size := by omega
    have hi : i+j < text.size := by omega
    have absent := h _ (Array.getElem_mem hi)
    have miss : pat[j]? ≠ text[i+j]? := by
      intro e
      rw [Array.getElem?_eq_getElem hi] at e
      exact absent (Array.mem_iff_getElem?.mpr ⟨_,e⟩)
    have zero : (prepare pat).value[text[i+j].val] = 0 := by
      by_contra ne
      exact absent (Array.mem_iff_getElem?.mpr
        ⟨_, (prepare_spec pat).1.seen _ (Nat.pos_of_ne_zero ne)⟩)
    have tested : inspect pat text i id pat.size = ⟨some j, 1⟩ := by
      rw [m, inspect]
      simp only [Measured.bind, pay, id_eq, ite_eq_right miss, Measured.pure]
    have distance : max 1 (badCharacter (prepare pat).value text i j) = pat.size := by
      simp only [badCharacter, Array.getElem?_eq_getElem hi, zero]
      omega
    have ih := disjoint_go h pos (i+pat.size) (left-pat.size) (by omega)
    simp only [Measured.bind, tested, distance, ih]
    rw [Nat.div_eq_sub_div pos (show pat.size ≤ text.size - i by omega),
      show text.size - i - pat.size = text.size - (i + pat.size) by omega, Nat.add_comm]
termination_by left
decreasing_by omega

/-- When the alphabets are disjoint, each mismatch skips an entire window. -/
theorem boyerMoore_disjoint {pat text : Array (Fin r)} (h : Disjoint pat text)
    (pos : 0 < pat.size) : (boyerMoore pat text).cost = text.size / pat.size :=
  disjoint_go h pos 0 _ rfl

end AlgorithmAnalysis.Substring
