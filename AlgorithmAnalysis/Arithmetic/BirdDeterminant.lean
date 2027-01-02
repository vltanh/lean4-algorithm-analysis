module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-!
# Bird's division-free determinant

Store the successive matrices. Each row contracts the entries strictly
to the right of its diagonal with a column, then adds a diagonal correction.
-/

@[expose] public section
namespace AlgorithmAnalysis.BirdDeterminant
open Measured Matrix Finset
variable {R : Type} [CommRing R] {n : ℕ}

inductive Product | term

abbrev Square (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

def step (a f : Square R n) : Measured Product (Square R n) :=
  (tabulate fun i => tabulate fun j =>
    (⟨(-∑ k ∈ Ioi i, f k k) * a i j + ∑ k ∈ Ioi i, f i k * a k j,
      1 + #(Ioi i)⟩ : Measured Product R)).map Matrix.of

theorem step_value (a f : Square R n) :
    (step a f).value = BirdDet.Spec.stepEntry a f := by
  simp only [step, Measured.map, tabulate_value, BirdDet.Spec.stepEntry_eq]

theorem step_cost (a f : Square R n) :
    (step a f).cost = n * (n + n * (n-1) / 2) := by
  simp only [step, Measured.map, tabulate_cost, Fin.card_Ioi, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Fin.sum_univ_eq_sum_range (fun i => n-1-i), sum_range_reflect (fun i => i), sum_range_id]

def iterate (a : Square R n) : ℕ → Measured Product (Square R n)
  | 0 => .pure a
  | k+1 => (iterate a k).bind (step a)

theorem iterate_spec (a : Square R n) (k : ℕ) :
    (iterate a k).value = (BirdDet.Spec.stepEntry a)^[k] a ∧
    (iterate a k).cost = k * (n * (n + n * (n-1) / 2)) := by
  induction k with
  | zero => simp [iterate, Measured.pure]
  | succ k ih =>
    simp only [iterate, Measured.bind, step_value, step_cost, ih.1, ih.2,
      Function.iterate_succ_apply', Nat.succ_mul, and_self]

def determinant : {n : ℕ} → Square R n → Measured Product R
  | 0, _ => .pure 1
  | n+1, a => (iterate a n).map fun f => (-1 : R)^n * f 0 0

/-- Count scalar products inside the steps. The sign adjustment is separate. -/
theorem determinant_spec (a : Square R n) :
    (determinant a).value = a.det ∧
    (determinant a).cost = (n-1) * (n * (n + n * (n-1) / 2)) := by
  rw [BirdDet.birdDetSpec_eq_det]
  cases n with
  | zero => simp [determinant, Measured.pure]
  | succ k =>
    obtain ⟨v, c⟩ := iterate_spec a k
    simp [determinant, Measured.map, v, c, BirdDet.Spec.birdDetSpec_succ]

end AlgorithmAnalysis.BirdDeterminant
