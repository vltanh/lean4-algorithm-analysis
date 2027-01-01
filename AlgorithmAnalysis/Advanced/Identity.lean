module
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.Order.Ring.NNRat

/-! Polynomial identity testing. Mathlib supplies the one-trial
Schwartz–Zippel theorem. We count complete independent trial transcripts,
including equality tests for two polynomials over an integral domain. -/

@[expose] public section
namespace AlgorithmAnalysis.IdentityTest
open Finset Fintype MvPolynomial
variable {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] {n : ℕ}
variable (f g : MvPolynomial (Fin n) R) (s : Finset R)

def draws (s : Finset R) (n r : ℕ) :=
  piFinset fun _ : Fin r => piFinset fun _ : Fin n => s

noncomputable def passes (r : ℕ) :=
  (draws s n r).filter fun t => ∀ i, eval (t i) f = eval (t i) g

omit [IsDomain R] in
theorem complete (eq : f = g) (r : ℕ) : passes f g s r = draws s n r := by
  simp [passes,eq]

omit [IsDomain R] in
theorem transcripts (r : ℕ) :
    passes f g s r = piFinset fun _ : Fin r =>
      (piFinset fun _ : Fin n => s).filter fun x => eval x (f-g) = 0 := by
  ext t
  simp [passes,draws,mem_piFinset,sub_eq_zero,forall_and]

theorem sound (ne : f ≠ g) (r : ℕ) :
    ((passes f g s r).card : ℚ≥0) / (draws s n r).card ≤
      ((f-g).totalDegree / (s.card : ℚ≥0)) ^ r := by
  rw [transcripts]
  simp only [draws,card_piFinset_const,Nat.cast_pow,← div_pow]
  apply NNRat.coe_le_coe.mp
  rw [NNRat.coe_pow,NNRat.coe_pow]
  exact pow_le_pow_left₀ (NNRat.coe_nonneg _)
    (NNRat.coe_le_coe.mpr (schwartz_zippel_totalDegree (sub_ne_zero.mpr ne) s)) r

end AlgorithmAnalysis.IdentityTest
