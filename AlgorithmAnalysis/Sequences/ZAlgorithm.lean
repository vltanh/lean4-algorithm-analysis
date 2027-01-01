module
public import AlgorithmAnalysis.Sequences.Substring

/-!
# Z-algorithm

For each positive offset, store the longest prefix matching there. The
half-open interval `[left,right)` records a copy of the prefix. A match
strictly inside it can be copied with no comparisons. A match reaching
the boundary needs comparisons only from the boundary onward.

Only equality tests on symbols count. The zero entry is conventional.
-/

@[expose] public section
namespace AlgorithmAnalysis.ZAlgorithm
open Measured Pattern
variable {α : Type} {x : Array α} {i k : ℕ}

def Match (x : Array α) (i k : ℕ) :=
  i + k ≤ x.size ∧ ∀ j < k, x[j]? = x[i+j]?

def Longest (x : Array α) (i k : ℕ) :=
  Match x i k ∧ (i + k < x.size → x[k]? ≠ x[i+k]?)

theorem Longest.iff (h : Longest x i k) (m : ℕ) : Match x i m ↔ m ≤ k := by
  constructor
  · intro ok
    by_contra bad
    exact h.2 (by have := ok.1; omega) (ok.2 _ (by omega))
  · intro le
    exact ⟨Nat.le_trans (Nat.add_le_add_left le i) h.1.1, fun j hj => h.1.2 j (by omega)⟩

def extend [DecidableEq α] (x : Array α) (i k : ℕ) : Measured Comparison ℕ :=
  if i+k < x.size then
    if x[k]? = x[i+k]? then
      let a := extend x i (k+1)
      ⟨a.value, 1+a.cost⟩
    else tick Comparison k
  else .pure k
termination_by x.size - (i+k)
decreasing_by omega

theorem extend_spec [DecidableEq α] {k : ℕ} (ok : Match x i k) :
    let z := extend x i k
    Longest x i z.value ∧ k ≤ z.value ∧
      k + z.cost = z.value + (if i+z.value < x.size then 1 else 0) := by
  rw [extend]
  split
  next valid =>
    split
    next hit =>
      have more : Match x i (k+1) := by
        refine ⟨by omega, ?_⟩
        intro j hj
        by_cases he : j = k
        · subst j; exact hit
        exact ok.2 j (by omega)
      have ⟨best, le, bill⟩ := extend_spec more
      dsimp only
      exact ⟨best, by omega, by omega⟩
    next miss =>
      exact ⟨⟨ok, fun _ => miss⟩, Nat.le_refl _, by simp [tick, valid]⟩
  next done =>
    exact ⟨⟨ok, fun h => (done h).elim⟩, Nat.le_refl _, by simp [Measured.pure, done]⟩
termination_by x.size - (i+k)
decreasing_by omega

structure State where
  z : Array ℕ
  left : ℕ
  right : ℕ
  deriving Repr

def prior (s : State) (j : ℕ) := s.z[j]?.getD 0

structure Valid (x : Array α) (i : ℕ) (s : State) : Prop where
  size : s.z.size = i
  zero : s.z[0]? = some 0
  entries : ∀ j, 0 < j → j < i → Longest x j (prior s j)
  before : s.left < i
  active : i < s.right → 0 < s.left
  bound : s.right ≤ x.size
  window : ∀ j, s.left+j < s.right → x[j]? = x[s.left+j]?

variable {s : State}

def seed (s : State) (i : ℕ) := min (prior s (i - s.left)) (s.right - i)

theorem Valid.seed_spec (v : Valid x i s) (hi : i < x.size) :
    Match x i (seed s i) ∧ (i + seed s i < s.right → Longest x i (seed s i)) := by
  have before := v.before
  have bound := v.bound
  have start : Match x i (seed s i) := by
    unfold seed
    refine ⟨by omega, ?_⟩
    intro j hj
    have small := v.active (by omega)
    have h := v.entries (i - s.left) (by omega) (by omega)
    have window := v.window (i - s.left + j) (by omega)
    rw [show s.left + (i - s.left + j) = i+j by omega] at window
    exact (h.1.2 j (by omega)).trans window
  refine ⟨start, fun short => ⟨start, ?_⟩⟩
  have small := v.active (by omega)
  have h := v.entries (i - s.left) (by omega) (by omega)
  have eq : prior s (i - s.left) = seed s i := by unfold seed at *; omega
  rw [eq] at h
  have window := v.window (i - s.left + seed s i) (by omega)
  rw [show s.left + (i - s.left + seed s i) = i + seed s i by omega] at window
  exact fun _ hit => h.2 (by omega) (hit.trans window.symm)

/-- Keep the match with the farthest endpoint. -/
def save (s : State) (i k : ℕ) : State :=
  if s.right < i+k then ⟨s.z.push k, i, i+k⟩
  else ⟨s.z.push k, s.left, s.right⟩

theorem save_z (s : State) (i k : ℕ) : (save s i k).z = s.z.push k := by
  unfold save
  split <;> rfl

theorem save_right (s : State) (i k : ℕ) :
    (save s i k).right = max s.right (i+k) := by
  unfold save
  split <;> dsimp only <;> omega

theorem Valid.save (v : Valid x i s) (best : Longest x i k) :
    Valid x (i+1) (save s i k) := by
  have h := v.before
  have bound := v.bound
  have endAt := best.1.1
  constructor
  · rw [save_z, Array.size_push, v.size]
  · rw [save_z, Array.getElem?_push, v.size, ite_eq_right (by omega), v.zero]
  · intro j hj hji
    unfold prior
    rw [save_z, Array.getElem?_push, v.size]
    split
    next he =>
      subst j
      exact best
    exact v.entries _ hj (by omega)
  · unfold ZAlgorithm.save
    split <;> dsimp only <;> omega
  · unfold ZAlgorithm.save
    split <;> dsimp only <;> intro active
    · omega
    · exact v.active (by omega)
  · rw [save_right]; omega
  · unfold ZAlgorithm.save
    split <;> dsimp only <;> intro j hj
    · exact best.1.2 _ (by omega)
    · exact v.window _ hj

variable [DecidableEq α]

def step (x : Array α) (i : ℕ) (s : State) : Measured Comparison State :=
  let k := seed s i
  if i+k < s.right then .pure (save s i k)
  else (extend x i k).map (save s i)

/-- A final successful comparison at the end of the array saves the mismatch.
Capping the endpoint at `size - 1` credits that saving to the same step. -/
theorem step_spec (v : Valid x i s) (hi : i < x.size) :
    let q := step x i s
    Valid x (i+1) q.value ∧
    q.cost + min s.right (x.size-1) ≤ 1 + min q.value.right (x.size-1) := by
  obtain ⟨ok, copy⟩ := v.seed_spec hi
  unfold step
  dsimp only
  split
  next h =>
    refine ⟨v.save (copy h), ?_⟩
    simp only [Measured.pure, save_right]
    omega
  next h =>
    obtain ⟨best, le, eq⟩ := extend_spec ok
    refine ⟨v.save best, ?_⟩
    simp only [Measured.map, save_right]
    have := best.1.1
    split at eq <;> omega

def scan (x : Array α) : ℕ → Measured Comparison State
  | 0 => .pure ⟨#[0],0,1⟩
  | n+1 => (scan x n).bind (step x (n+1))

theorem scan_spec (x : Array α) (n : ℕ) (hn : n < x.size) :
    let z := scan x n
    Valid x (n+1) z.value ∧
    z.cost + min 1 (x.size-1) ≤ n + min z.value.right (x.size-1) := by
  induction n with
  | zero =>
    simp only [scan, Measured.pure]
    refine ⟨⟨rfl, rfl, ?_, by decide, ?_, hn, ?_⟩, Nat.le_refl _⟩
    · intro j hj h; omega
    · exact fun h => (Nat.lt_irrefl _ h).elim
    · intro j _; rw [Nat.zero_add]
  | succ k ih =>
    obtain ⟨ok, budget⟩ := ih (by omega)
    have ⟨next, price⟩ := step_spec ok hn
    rw [scan]
    dsimp only [Measured.bind]
    exact ⟨next, by omega⟩

def build (x : Array α) : Measured Comparison (Array ℕ) :=
  if x.size = 0 then .pure #[] else (scan x (x.size-1)).map State.z

def Table (x : Array α) (a : Array ℕ) :=
  a.size = x.size ∧ a[0]?.getD 0 = 0 ∧
    ∀ i, 0 < i → i < x.size → Longest x i (a[i]?.getD 0)

theorem build_spec (x : Array α) :
    (build x).Ensures (2*x.size-3) (Table x) := by
  unfold build
  split
  next hz => simp [Measured.Ensures, Measured.pure, Table, hz]
  next hp =>
    obtain ⟨v, bill⟩ := scan_spec x (x.size-1) (by omega)
    have hv := v.size
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Measured.map]; omega
    · simp only [Measured.map]; omega
    · simp [Measured.map, v.zero]
    · intro i hi lt
      exact v.entries i hi (by omega)

/-- Pattern symbols immediately precede the text. A match needs only the
first `p.size` equalities, so no special separator symbol is required. -/
def occurrences (p t : Array α) : Measured Comparison (List ℕ) :=
  if p.size = 0 then .pure (List.range (t.size + 1))
  else (build (p ++ t)).map fun z =>
    (List.range (t.size + 1)).filter fun i => decide (p.size ≤ z[p.size+i]?.getD 0)

omit [DecidableEq α] in
theorem match_append (p t : Array α) (i : ℕ) :
    Match (p ++ t) (p.size+i) p.size ↔ Substring.Occurs p t i := by
  unfold Match Substring.Occurs
  rw [Array.size_append]
  constructor
  · rintro ⟨le, h⟩
    refine ⟨by omega, fun j hj => ?_⟩
    have atJ := h j hj
    rwa [Array.getElem?_append_left hj, Array.getElem?_append_right (by omega),
      show p.size + i + j - p.size = i+j by omega] at atJ
  · rintro ⟨le, h⟩
    refine ⟨by omega, fun j hj => ?_⟩
    rw [Array.getElem?_append_left hj, Array.getElem?_append_right (by omega),
      show p.size + i + j - p.size = i+j by omega]
    exact h _ hj

theorem occurrences_spec (p t : Array α) :
    let z := occurrences p t
    z.cost ≤ 2*(p.size+t.size)-3 ∧ z.value.Pairwise (· < ·) ∧
    ∀ i, i ∈ z.value ↔ Substring.Occurs p t i := by
  unfold occurrences
  split
  next empty =>
    refine ⟨Nat.zero_le _, List.pairwise_lt_range, ?_⟩
    intro i
    simp [Measured.pure, Substring.Occurs, empty, Nat.lt_succ_iff]
  next pos =>
    have ⟨cost, size, _, entries⟩ := build_spec (p ++ t)
    rw [Array.size_append] at size cost
    refine ⟨cost, List.pairwise_lt_range.filter _, ?_⟩
    intro i
    simp only [Measured.map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    by_cases h : i < t.size
    · have e := entries (p.size+i) (by omega) (by rw [Array.size_append]; omega)
      rw [← match_append, e.iff, and_iff_right (by omega)]
    · rw [Array.getElem?_eq_none (by omega)]
      simp only [Option.getD_none, Substring.Occurs]
      constructor
      · rintro ⟨_, le⟩; omega
      · rintro ⟨le, _⟩; omega

/-- Convert between Z start positions and KMP exclusive end positions. -/
theorem agrees_kmp (p t : Array α) (i : ℕ) :
    i ∈ (occurrences p t).value ↔
      i+p.size ∈ (Pattern.kmp p.toList t.toList).value := by
  rw [(occurrences_spec p t).2.2, Pattern.kmp_iff, Array.length_toList]
  by_cases h : i+p.size ≤ t.size
  · rw [Substring.occurs_iff, List.prefix_iff_eq_take, List.suffix_iff_eq_drop,
      List.length_take, Array.length_toList, Array.length_toList, Nat.min_eq_left h,
      Nat.add_sub_cancel, List.take_drop, and_iff_right h, and_iff_right (by omega)]
  · exact ⟨fun a => (h a.1).elim, fun b => (h b.1).elim⟩

/-- A positive shift is a period when it matches to the end. The last
copy of the repeated block may be a proper prefix. -/
def Period (x : Array α) (p : ℕ) :=
  0 < p ∧ p ≤ x.size ∧ ∀ j < x.size-p, x[j]? = x[p+j]?

def periods (x : Array α) : Measured Comparison (List ℕ) :=
  (build x).map fun z =>
    (List.range (x.size+1)).filter fun p => decide (0 < p ∧ x.size-p ≤ z[p]?.getD 0)

theorem periods_spec (x : Array α) :
    let z := periods x
    z.cost ≤ 2*x.size-3 ∧ z.value.Pairwise (· < ·) ∧ ∀ p, p ∈ z.value ↔ Period x p := by
  have ⟨cost, _, _, entries⟩ := build_spec x
  refine ⟨cost, List.pairwise_lt_range.filter _, ?_⟩
  intro p
  simp only [periods, Measured.map, List.mem_filter, List.mem_range, decide_eq_true_eq, Period]
  by_cases active : 0 < p ∧ p < x.size
  · have h := entries p active.1 active.2
    rw [← h.iff]
    unfold Match
    exact ⟨fun ⟨_,lo,_,eq⟩ => ⟨lo, by omega, eq⟩,
      fun ⟨lo,_,eq⟩ => ⟨by omega,lo,by omega,eq⟩⟩
  · constructor
    · rintro ⟨le, lo, _⟩
      exact ⟨lo, by omega, fun _ h => (by omega)⟩
    · rintro ⟨lo, le, _⟩
      exact ⟨by omega, lo, by omega⟩

section Attainment

/-- The last symbol disagrees with each preceding symbol. -/
def witness (a b : α) (n : ℕ) := (Array.replicate (n+1) a).push b

omit [DecidableEq α] in
theorem witness_size (a b : α) (n : ℕ) : (witness a b n).size = n+2 := by
  simp [witness]

variable {a b : α} {n : ℕ}

omit [DecidableEq α] in
theorem witness_longest (hne : a ≠ b) (pos : 0 < i) (hi : i ≤ n+1) :
    Longest (witness a b n) i (n+1-i) := by
  refine ⟨⟨by rw [witness_size]; omega, ?_⟩, ?_⟩
  · intro j hj
    simp only [witness, Array.getElem?_push, Array.size_replicate, Array.getElem?_replicate,
      ite_true, ite_false, show j < n+1 by omega,
      show j ≠ n+1 by omega, show i+j ≠ n+1 by omega, show i+j < n+1 by omega]
  · intro _
    simp only [witness, Array.getElem?_push, Array.size_replicate, Array.getElem?_replicate,
      ite_true, ite_false,
      show n+1-i < n+1 by omega, show n+1-i ≠ n+1 by omega,
      show i + (n+1-i) = n+1 by omega]
    exact fun h => hne (Option.some.inj h)

omit [DecidableEq α] in
theorem witness_value (hne : a ≠ b) (pos : 0 < i) (hi : i ≤ n+1)
    (best : Longest (witness a b n) i k) : k = n+1-i := by
  have w := witness_longest hne pos hi
  exact Nat.le_antisymm ((w.iff _).mp best.1) ((best.iff _).mp w.1)

theorem witness_step (hne : a ≠ b) (hi : i ≤ n+1) (v : Valid (witness a b n) i s)
    (hr : s.right ≤ n+1) :
    let z := step (witness a b n) i s
    z.value.right = n+1 ∧ z.cost + (s.right - i) = n+2-i := by
  have before := v.before
  have seed_eq : seed s i = s.right - i := by
    unfold seed
    by_cases active : i < s.right
    · have small := v.active active
      have w := witness_value hne (i := i - s.left) (n := n)
        (by omega) (by omega) (v.entries _ (by omega) (by omega))
      rw [w]; omega
    · omega
  have start := (v.seed_spec (by rw [witness_size]; omega)).1
  obtain ⟨best, _, bill⟩ := extend_spec start
  have endAt := witness_value hne (by omega) hi best
  rw [witness_size, ite_eq_left (by omega)] at bill
  simp only [step, ite_eq_right (show ¬ i + seed s i < s.right by omega), Measured.map,
    save_right]
  omega

theorem witness_scan (hne : a ≠ b) (k : ℕ) (hk : k ≤ n) :
    let z := scan (witness a b n) (k+1)
    z.value.right = n+1 ∧ z.cost = n+1+k := by
  induction k with
  | zero =>
    have valid := (scan_spec (witness a b n) 0 (by rw [witness_size]; omega)).1
    have h := witness_step hne (i := 1) (by omega) valid (by simp [scan, Measured.pure])
    simpa [scan, Measured.pure, Measured.bind, Nat.add_assoc] using h
  | succ k ih =>
    have ih' := ih (by omega)
    have valid := (scan_spec (witness a b n) (k+1) (by rw [witness_size]; omega)).1
    obtain ⟨r, bill⟩ := witness_step hne (by omega) valid (by omega)
    rw [scan]
    dsimp only [Measured.bind]
    exact ⟨r, by omega⟩

theorem sharp (hne : a ≠ b) (n : ℕ) :
    (build (witness a b n)).cost = 2*(n+2)-3 := by
  have cost := (witness_scan hne n (Nat.le_refl _)).2
  simp only [build, witness_size, Nat.succ_ne_zero, ite_false, Measured.map,
    show n + 2 - 1 = n+1 by omega]
  omega

end Attainment

end AlgorithmAnalysis.ZAlgorithm
