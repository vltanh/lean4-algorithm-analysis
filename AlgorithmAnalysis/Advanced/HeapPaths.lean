module
public import AlgorithmAnalysis.Advanced.Amortized
public import AlgorithmAnalysis.DataStructures.HeapBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-! Upward exchanges from one-based positions in a binary heap. -/

@[expose] public section
namespace AlgorithmAnalysis.HeapPaths
open Finset

/-- With strictly decreasing arrivals in a min-heap, the new key is
smaller than every ancestor and is swapped all the way to the root. -/
def rise (i : ℕ) : ℕ :=
  if i ≤ 1 then 0 else rise (i/2) + 1
termination_by i

theorem log_cost (i : ℕ) : rise i = Nat.log 2 i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [rise]
    split
    · interval_cases i <;> decide
    · rw [ih (i/2) (by omega), Nat.log_div_base]
      have := Nat.le_log_of_pow_le (b := 2) (x := 1) (y := i) (by decide) (by simp; omega)
      omega

theorem insertion (k : ℕ) :
    k * 2^k ≤ ∑ i ∈ range (2^(k+1)), rise (i+1) := by
  rw [pow_succ,mul_two,sum_range_add]
  apply le_add_left
  have h := sum_le_sum (s := range (2^k)) (f := fun _ => k)
    (g := fun i => rise (2^k+i+1)) (fun i _ => by
      rw [log_cost]
      exact Nat.le_log_of_pow_le (by decide) (by omega))
  simpa [mul_comm] using h

end AlgorithmAnalysis.HeapPaths
