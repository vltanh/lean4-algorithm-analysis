module
public import AlgorithmAnalysis.Core.Binary
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Population counts and intervals
Halving returns both the weight of the boundary and the sum of the
weights below it. This avoids an additional popcount at each odd step.
-/
@[expose] public section
namespace AlgorithmAnalysis.BitCounts
open RankCarry Finset Measured

inductive Step | digit

def digits (n : ℕ) := if n = 0 then 0 else Nat.log 2 n + 1

def counts (n : ℕ) : Measured Step (ℕ × ℕ) :=
  if n = 0 then .pure (0,0)
  else
    let z := counts (n/2)
    let b := n%2
    ⟨(z.value.1+b, 2*z.value.2 + n/2 + b*z.value.1), z.cost+1⟩
termination_by n
decreasing_by omega

theorem pop_double (i : ℕ) : pop (2*i) = pop i := by
  by_cases h : i = 0
  · simp [h]
  rw [pop_step (by omega : 2*i ≠ 0),show 2*i/2=i by omega,show 2*i%2=0 by omega,Nat.add_zero]

theorem pairs (k : ℕ) :
    ∑ i ∈ range (2*k), pop i = 2*(∑ i ∈ range k, pop i)+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,pop_double,
      pop_step (Nat.succ_ne_zero (2*k)),sum_range_succ pop k,
      show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]
    omega

theorem counts_spec (n : ℕ) :
    (counts n).value = (pop n,∑ i ∈ range n, pop i) ∧ (counts n).cost = digits n := by
  rw [counts]
  split
  next z => simp [z,Measured.pure,digits]
  next nz =>
    obtain ⟨val,c⟩ := counts_spec (n/2)
    simp only [val,c]
    rw [pop_step nz]
    constructor
    · by_cases even : n%2=0
      · rw [even,zero_mul,Nat.add_zero,← pairs,show 2*(n/2)=n by omega,Nat.add_zero]
      · have e : ∑ i ∈ range n, pop i = 2*(∑ i ∈ range (n/2), pop i) + n/2 + pop (n/2) := by
          rw [← pairs,← pop_double (n/2),← sum_range_succ,show 2*(n/2)+1=n by omega]
        rw [e,show n%2=1 by omega,one_mul]
    · by_cases h : n < 2
      · rw [show n = 1 by omega]
        decide
      simp only [digits,ite_eq_right nz,ite_eq_right (show n/2 ≠ 0 by omega)]
      rw [Nat.log_of_one_lt_of_le (b := 2) (by decide) (show 2 ≤ n by omega)]
termination_by n
decreasing_by omega

def interval (l r : ℕ) : Measured Step ℕ :=
  (counts r).bind fun a => (counts l).map fun b => a.2-b.2

theorem interval_spec {l r : ℕ} (h : l ≤ r) :
    (interval l r).value = ∑ i ∈ Ico l r, pop i ∧
    (interval l r).cost = digits r + digits l := by
  obtain ⟨a,b⟩ := counts_spec l
  obtain ⟨c,d⟩ := counts_spec r
  simp only [interval,Measured.bind,Measured.map,a,b,c,d]
  have e := sum_range_add_sum_Ico pop h
  exact ⟨by omega,trivial⟩

end AlgorithmAnalysis.BitCounts
