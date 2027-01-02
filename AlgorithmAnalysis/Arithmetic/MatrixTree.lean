module
public import AlgorithmAnalysis.Arithmetic.BirdDeterminant
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Weighted matrix tree theorem

Index the nonroot vertices by `Fin n` and write `none` for the root.
Expansion in the rows chooses a parent at each nonroot vertex. Choices
that miss the root admit a nonzero null vector. For a rooted tree only
the identity permutation contributes to the remaining determinant.
-/

@[expose] public section
namespace AlgorithmAnalysis.MatrixTree
open Matrix Finset Measured
variable {R : Type} [CommRing R] {n : ℕ}

abbrev Parent (n : ℕ) := Fin n → Option (Fin n)
abbrev Weight (R : Type) (n : ℕ) := Fin n → Option (Fin n) → R

/-- Following the chosen parents from `i` reaches the root in finitely many steps. -/
inductive Reaches (f : Parent n) : Fin n → Prop
  | root {i} (h : f i = none) : Reaches f i
  | edge {i j} (h : f i = some j) (path : Reaches f j) : Reaches f i

def Tree (f : Parent n) : Prop := ∀ i, Reaches f i

variable {f : Parent n} {i j : Fin n}

theorem next (e : f i = some j) : Reaches f i ↔ Reaches f j := by
  refine ⟨fun h => ?_, Reaches.edge e⟩
  cases h with
  | root h => simp [h] at e
  | edge h path => rw [h] at e; exact Option.some.inj e ▸ path

theorem no_loop (h : Reaches f i) : f i ≠ some i := by
  induction h with
  | root h => simp [h]
  | @edge i j h _ ih =>
    intro e
    rw [h] at e
    cases Option.some.inj e
    exact ih h

def edgeRow (R : Type) [CommRing R] (i : Fin n) (p : Option (Fin n)) (j : Fin n) : R :=
  (if i = j then 1 else 0) - (if p = some j then 1 else 0)

def choice (R : Type) [CommRing R] (f : Parent n) : Matrix (Fin n) (Fin n) R :=
  .of fun i => edgeRow R i (f i)

theorem only_identity (h : Tree f) (σ : Equiv.Perm (Fin n))
    (nz : ∀ j, choice R f (σ j) j ≠ 0) : σ = 1 := by
  have entry (i) : σ i = i ∨ f i = some (σ.symm i) := by
    have t := nz (σ.symm i)
    rw [Equiv.apply_symm_apply] at t
    by_cases e : f i = some (σ.symm i)
    · exact Or.inr e
    left
    by_cases u : i = σ.symm i
    · simpa using congrArg σ u
    · simp [choice, edgeRow, e, u] at t
  apply Equiv.ext
  intro i
  change σ i = i
  induction h i with
  | root e => exact (entry _).resolve_right (by simp [e])
  | @edge i j e _ ih =>
    rcases entry i with u | u
    · exact u
    rw [e] at u
    have t := congrArg σ (Option.some.inj u)
    rw [ih, Equiv.apply_symm_apply] at t
    exact t ▸ ih

theorem det_tree (R : Type) [CommRing R] (h : Tree f) : (choice R f).det = 1 := by
  rw [det_apply', sum_eq_single 1]
  · simp [choice, edgeRow, fun i => no_loop (h i)]
  · intro σ _ ne
    obtain ⟨i, hi⟩ : ∃ i, choice R f (σ i) i = 0 := by
      by_contra! hn
      exact ne (only_identity h σ hn)
    rw [prod_eq_zero (f := fun j => choice R f (σ j) j) (mem_univ i) hi, mul_zero]
  · simp

theorem det_cycle (R : Type) [CommRing R] (h : ¬Tree f) : (choice R f).det = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  let v : Fin n → R := fun j => if Reaches f j then 0 else 1
  have hv : choice R f *ᵥ v = 0 := by
    funext j
    change ∑ k, choice R f j k * v k = 0
    simp only [choice, of_apply, edgeRow, sub_mul, sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Fintype.sum_ite_eq]
    cases e : f j with
    | none => simp [v, Reaches.root e]
    | some k => simp [v, next e]
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := i)
  simp [v, hi]

/-- Delete the root's row and column from the outdegree Laplacian. -/
def minor (w : Weight R n) : Matrix (Fin n) (Fin n) R :=
  let d := cache fun i => ∑ p, w i p
  .of fun i j => (if i = j then d i else 0) - w i (some j)

theorem rows (w : Weight R n) :
    minor w = Matrix.of fun i => ∑ p, fun j => w i p * edgeRow R i p j := by
  ext i j
  simp only [minor, of_apply, cache_at, edgeRow, mul_sub, mul_ite, mul_one, mul_zero]
  by_cases e : i = j <;> simp [e]

theorem expand (w : Weight R n) :
    (minor w).det = ∑ f : Parent n, (∏ i, w i (f i)) * (choice R f).det := by
  let d := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap
  rw [rows]
  change d (fun i => ∑ p, fun j => w i p * edgeRow R i p j) = _
  rw [MultilinearMap.map_sum d (fun i p j => w i p * edgeRow R i p j)]
  exact sum_congr rfl fun f _ => det_mul_column (fun i => w i (f i)) (choice R f)

def count (w : Weight R n) := BirdDeterminant.determinant (minor w)

open scoped Classical in
theorem count_spec (w : Weight R n) :
    (count w).value = ∑ f : Parent n, if Tree f then ∏ i, w i (f i) else 0 := by
  rw [count, (BirdDeterminant.determinant_spec _).1, expand]
  refine sum_congr rfl fun f _ => ?_
  by_cases h : Tree f
  · rw [det_tree R h, mul_one, ite_eq_left h]
  · rw [det_cycle R h, mul_zero, ite_eq_right h]

theorem count_cost (w : Weight R n) :
    (count w).cost = (n-1) * (n * (n + n * (n-1) / 2)) :=
  (BirdDeterminant.determinant_spec _).2

end AlgorithmAnalysis.MatrixTree
