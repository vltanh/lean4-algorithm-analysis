module
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! Execute the comparison-cost recursion in the expectation algebra.
On n+1 distinct keys each of the n+1 pivot ranks occurs equally often.
Its two child sizes are the rank and its reflection. -/

@[expose] public section
namespace AlgorithmAnalysis.PivotMean
open Finset

def mean : ℕ → ℕ → ℚ
  | 0, _ => 0
  | _+1, 0 => 0
  | fuel+1, n+1 =>
    (∑ i : Fin (n+1), ((n : ℚ) + mean fuel i.val + mean fuel i.rev.val)) / ((n : ℚ)+1)

def harmonic : ℕ → ℚ
  | 0 => 0
  | n+1 => harmonic n + 1/((n : ℚ)+1)

def formula (n : ℕ) := 2*((n : ℚ)+1)*harmonic n - 4*n

theorem prefix_sum (n : ℕ) :
    2 * ∑ i ∈ range n, formula i = n * formula n - (n : ℚ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [formula, harmonic, Nat.cast_succ]
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem reflect (n : ℕ) (f : ℕ → ℚ) :
    ∑ i : Fin n, f i.rev.val = ∑ i : Fin n, f i.val := by
  let e : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem exact (fuel n : ℕ) (h : n ≤ fuel) : mean fuel n = formula n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this,mean,formula,harmonic]
  | succ fuel ih =>
    cases n with
    | zero => simp [mean,formula,harmonic]
    | succ n =>
      have sub (i : Fin (n+1)) : mean fuel i.val = formula i.val :=
        ih i.val (by omega)
      rw [mean]
      simp only [sub, sum_add_distrib, reflect (n+1) formula, Fin.sum_univ_eq_sum_range,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      rw [div_eq_iff (by positivity)]
      have p := prefix_sum (n+1)
      rw [Nat.cast_succ] at p
      linarith

end AlgorithmAnalysis.PivotMean
