module
public import AlgorithmAnalysis.Sequences.Ordering
public meta import AlgorithmAnalysis.Sequences.Ordering

@[expose] public section
/-! # Run a sort and reuse its correctness and comparison bound -/
open AlgorithmAnalysis.Ordering

#eval insertion [1, 2, 3, 4]
#eval insertion [4, 3, 2, 1]

#guard (insertion [1, 2, 3, 4]).cost == 3
#guard (insertion [4, 3, 2, 1]).cost == 6
#guard (insertion [2, 3, 1, 2]).value == [1, 2, 2, 3]

/-- The budget applies to every list, including the empty list and repeated keys. -/
theorem withinBudget (xs : List Nat) :
    (insertion xs).Ensures (xs.length * (xs.length - 1) / 2) (Ordered xs) :=
  insertion_spec xs

/-- Every input of length four fits a six-comparison budget. -/
example (xs : List Nat) (size : xs.length = 4) : (insertion xs).cost ≤ 6 := by
  have bound := (withinBudget xs).1
  rw [size] at bound
  exact bound

/-- The postcondition combines preservation of the entries and sortedness. -/
example (xs : List Nat) :
    (insertion xs).value.Perm xs ∧ (insertion xs).value.Pairwise (· ≤ ·) :=
  (withinBudget xs).2
