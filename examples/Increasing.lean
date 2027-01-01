module
public import AlgorithmAnalysis.Sequences.Increasing
public meta import AlgorithmAnalysis.Sequences.Increasing

/-! # Reading a record of increasing heights

A list of minimal final heights need not occur in the original order.
Keep predecessor chains to recover a sequence that does.
-/
@[expose] public section
namespace Heights
open AlgorithmAnalysis

def samples := [3, 4, 5, 1, 1]
#eval Subsequence.tails samples
#eval Subsequence.lis samples
#eval Increasing.recover samples
#guard (Subsequence.tails samples).value == [1, 4, 5]
#guard !(Subsequence.tails samples).value.isSublist samples
#guard (Increasing.recover samples).value == [3, 4, 5]
#guard (Subsequence.lis samples).cost == (Increasing.recover samples).cost

/-- Every strictly increasing sample of length `k` yields a lower bound. -/
theorem lower_bound {xs ys : List ℕ} (sub : ys.Sublist xs) (order : ys.Pairwise (· < ·)) :
    ys.length ≤ (Increasing.recover xs).value.length :=
  (Increasing.recover_spec xs).2.2.1 ys sub order

/-- A bound for the length algorithm transfers to the reconstruction. -/
theorem transfer (xs : List ℕ) (budget : ℕ) (h : (Subsequence.lis xs).cost ≤ budget) :
    (Increasing.recover xs).cost ≤ budget := by
  rw [(Increasing.recover_spec xs).2.2.2.2]
  exact h

end Heights
