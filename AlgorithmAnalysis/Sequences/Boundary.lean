module
public import AlgorithmAnalysis.Core.Threshold

@[expose] public section
namespace AlgorithmAnalysis.Boundary

/-! # Exponential search

Probe indices 0, 1, 3, 7, … until the predicate succeeds or the next probe
would leave the interval. Search only the gap between the known boundaries.
-/

def bracket (p : ℕ → Bool) (n s i : ℕ) : Measured Probe ℕ :=
  if i < n then
    (Measured.mk (p i) 1).bind fun ok =>
      if ok then binary p s (i-s) else bracket p n (i+1) (2*i+1)
  else binary p s (n-s)
termination_by n-i
decreasing_by omega

def exponential (p : ℕ → Bool) (n : ℕ) := bracket p n 0 0

private theorem gap {p : ℕ → Bool} (h : Monotone p) {s j n k : ℕ}
    (sj : s ≤ j) (jn : j ≤ n) (early : ∀ t < s, p t = false) (late : j < n → p j = true)
    (high : j + 1 ≤ 2^k) (low : 2^k ≤ 2*s+1) :
    let z := binary p s (j-s)
    z.cost ≤ k ∧ k ≤ Nat.clog 2 (z.value+1) ∧ First p 0 n z.value := by
  obtain ⟨cost,l,u,before,stop⟩ := binary_spec h s (j-s)
  refine ⟨cost.trans (Nat.clog_le_of_le_pow (by omega)), ?_, Nat.zero_le _, by omega, ?_, ?_⟩
  · by_contra! lt
    have bad := Nat.pow_le_pow_right (show 0 < 2 by decide) lt
    rw [Nat.pow_succ] at bad
    have := Nat.le_pow_clog (by decide : 1 < 2) ((binary p s (j-s)).value+1)
    omega
  · intro t _ lt
    rcases lt_or_ge t s with ts | ts
    · exact early t ts
    · exact before t ts lt
  · intro lt
    by_cases eq : (binary p s (j-s)).value = j
    · rw [eq]
      exact late (by omega)
    · exact stop (by omega)

/-- At the start of stage k, the first k probes have failed. -/
private theorem bracket_spec {p : ℕ → Bool} (h : Monotone p) (n s i k : ℕ)
    (sn : s ≤ n) (si : s ≤ i) (width : i ≤ 2*s)
    (pow : i+1 = 2^k) (early : ∀ t < s, p t = false) :
    let z := bracket p n s i
    z.cost + k ≤ 2 * Nat.clog 2 (z.value+1) + 1 ∧ First p 0 n z.value := by
  rw [bracket]
  by_cases inside : i < n
  · cases e : p i with
    | true =>
      obtain ⟨cost,steps,spec⟩ := gap h si inside.le early (fun _ => e) pow.le (by omega)
      simp only [inside, ite_true, Measured.bind]
      exact ⟨by omega, spec⟩
    | false =>
      have ih := bracket_spec h n (i+1) (2*i+1) (k+1) inside (by omega) (by omega)
        (by rw [Nat.pow_succ, ← pow]; omega) (fun t lt => earlier_false h (by omega) e)
      simp only [inside, ite_true, Measured.bind, Bool.false_eq_true, ite_false]
      exact ⟨by have := ih.1; omega, ih.2⟩
  · obtain ⟨cost,steps,spec⟩ := gap (k := k) h sn le_rfl early (by intros; omega)
      (by omega) (by omega)
    simp only [inside, ite_false]
    exact ⟨by omega, spec⟩
termination_by n-i
decreasing_by omega

theorem exponential_spec {p : ℕ → Bool} (h : Monotone p) (n : ℕ) :
    let z := exponential p n
    z.Ensures (2 * Nat.clog 2 (z.value+1) + 1) (First p 0 n) := by
  exact bracket_spec h n 0 0 0 (Nat.zero_le n) le_rfl le_rfl rfl (by intros; omega)

theorem exponential_agree {p : ℕ → Bool} (h : Monotone p) (n : ℕ) :
    (exponential p n).value = (binary p 0 n).value :=
  (exponential_spec h n).2.unique (binary_spec h 0 n).2

/-! ## Equal ranges in a sorted vector -/

variable {α : Type} [LinearOrder α] {n : ℕ}

def lower (a : Vector α n) (x : α) := binary (fun i =>
  if h : i < n then decide (x ≤ a[i]) else true) 0 n

def upper (a : Vector α n) (x : α) := binary (fun i =>
  if h : i < n then decide (x < a[i]) else true) 0 n

private theorem vector_spec (a : Vector α n) (h : Monotone a.get)
    (q : α → Bool) (mq : Monotone q) :
    (binary (fun i => if hi : i < n then q a[i] else true) 0 n).Ensures
      (Nat.clog 2 (n+1)) (fun b => b ≤ n ∧ ∀ i : Fin n, i.val < b ↔ q (a.get i) = false) := by
  let p := fun i => if hi : i < n then q a[i] else true
  have mp : Monotone p := by
    intro i j ij
    by_cases jn : j < n
    · simp only [p, dite_eq_left (lt_of_le_of_lt ij jn), dite_eq_left jn]
      exact mq (h (show (⟨i,by omega⟩ : Fin n) ≤ ⟨j,jn⟩ from ij))
    · simp only [p, dite_eq_right jn]
      exact Bool.le_true _
  apply (binary_spec mp 0 n).weaken le_rfl
  rintro b ⟨_,u,before,last⟩
  refine ⟨by omega, fun i => ?_⟩
  have e : p i.val = q (a.get i) := by rw [show p i.val = q a[i.val] by simp [p]]; rfl
  rw [← e]
  constructor
  · exact before _ (Nat.zero_le _)
  · intro f
    by_contra! le
    exact Bool.eq_false_iff.mp (earlier_false mp le f) (last (by omega))

theorem lower_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (lower a x).Ensures (Nat.clog 2 (n+1))
      (fun l => l ≤ n ∧ ∀ i : Fin n, i.val < l ↔ a.get i < x) := by
  have mq : Monotone (fun y => decide (x ≤ y)) := by
    intro i j le
    exact Bool.le_iff_imp.mpr fun hi => decide_eq_true ((of_decide_eq_true hi).trans le)
  simpa [lower] using vector_spec a h _ mq

theorem upper_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (upper a x).Ensures (Nat.clog 2 (n+1))
      (fun u => u ≤ n ∧ ∀ i : Fin n, i.val < u ↔ a.get i ≤ x) := by
  have mq : Monotone (fun y => decide (x < y)) := by
    intro i j le
    exact Bool.le_iff_imp.mpr fun hi => decide_eq_true ((of_decide_eq_true hi).trans_le le)
  simpa [upper] using vector_spec a h _ mq

def locate (a : Vector α n) (x : α) := (lower a x).bind fun l =>
  (upper a x).map fun u => (l,u)

theorem locate_spec (a : Vector α n) (h : Monotone a.get) (x : α) :
    (locate a x).Ensures (2 * Nat.clog 2 (n+1))
      (fun b => b.1 ≤ b.2 ∧ b.2 ≤ n ∧ ∀ i : Fin n, a.get i = x ↔ b.1 ≤ i.val ∧ i.val < b.2) := by
  rw [Nat.two_mul]
  apply (lower_spec a h x).bind
  rintro l ⟨ln,ll⟩
  apply (upper_spec a h x).map
  rintro u ⟨un,uu⟩
  refine ⟨?_,un,fun i => ?_⟩
  · change l ≤ u
    by_contra! lt
    have lu := (ll ⟨u, by omega⟩).mp lt
    exact Nat.lt_irrefl u ((uu ⟨u,by omega⟩).mpr lu.le)
  · change a.get i = x ↔ l ≤ i.val ∧ i.val < u
    rw [← not_lt, ll, uu, not_lt, le_antisymm_iff, and_comm]

private theorem count_interval (x : α) (xs : List α) (l u : ℕ)
    (bound : u ≤ xs.length)
    (occurs : ∀ i (hi : i < xs.length), xs[i] = x ↔ l ≤ i ∧ i < u) :
    xs.count x = u - l := by
  induction xs generalizing l u with
  | nil => simp at bound; simp [bound]
  | cons y ys ih =>
    have tail : ys.count x = (u-1) - (l-1) := by
      apply ih
      · simp only [List.length_cons] at bound
        omega
      · intro i hi
        have step := occurs (i+1) (by simpa)
        rw [List.getElem_cons_succ] at step
        rw [step]
        omega
    have head : y = x ↔ l ≤ 0 ∧ 0 < u := occurs 0 (by simp)
    simp only [List.count_cons,tail,beq_iff_eq,head]
    split <;> omega

/-- The equal range has exactly the multiplicity of the query key. -/
theorem locate_count (a : Vector α n) (h : Monotone a.get) (x : α) :
    (locate a x).value.2 - (locate a x).value.1 = a.count x := by
  obtain ⟨_,_,bound,occurs⟩ := locate_spec a h x
  rw [← Vector.count_toList]
  symm
  apply count_interval _ _ _ _ (by simpa)
  intro i hi
  rw [Vector.getElem_toList]
  exact occurs ⟨i,by simpa using hi⟩

theorem locate_mem (a : Vector α n) (h : Monotone a.get) (x : α) :
    x ∈ a ↔ (locate a x).value.1 < (locate a x).value.2 := by
  rw [← Vector.count_pos_iff, ← locate_count a h]
  omega

end AlgorithmAnalysis.Boundary
