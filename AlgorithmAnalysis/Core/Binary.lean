module
public import Mathlib.Data.Nat.Log

/-! Binary digit counts for level-by-level resource bounds. -/

@[expose] public section
namespace AlgorithmAnalysis.RankCarry

/-- Number of set bits in a natural number. -/
def pop : ℕ → ℕ
  | 0 => 0
  | n+1 => pop ((n+1)/2) + (n+1)%2

@[simp] theorem pop_zero : pop 0 = 0 := pop.eq_1

theorem pop_step {n : ℕ} (h : n ≠ 0) : pop n = pop (n / 2) + n % 2 := by
  cases n with
  | zero => contradiction
  | succ k => rw [pop]

end AlgorithmAnalysis.RankCarry
