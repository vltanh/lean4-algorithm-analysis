module
public import AlgorithmAnalysis.Sequences.Frequency
public meta import AlgorithmAnalysis.Sequences.Frequency

@[expose] public section
/-! # When does presorting pay for frequency queries?

All comparisons of two keys have unit price. Sorting is charged once.
The budget ignores list lengths, vector construction and arithmetic.
-/
open AlgorithmAnalysis.Frequency

def data := (List.range 64).map (· % 10)
def requests := [0, 1, 5, 8, 11, 0, 9]

#eval linear data [0]
#eval indexed data [0]
#eval adaptive data [0]
#eval linear data requests
#eval indexed data requests
#eval adaptive data requests

#guard (linear data [0]).cost == 64
#guard (indexed data [0]).cost == 293
#guard (adaptive data [0]).cost == 64
#guard (linear data requests).cost == 448
#guard (indexed data requests).cost == 368
#guard (adaptive data requests).cost == 368
#guard (adaptive data requests).value == [7, 7, 6, 6, 0, 7, 6]
#guard (adaptive data requests).cost ≤ 419
#guard indexBudget 64 7 == 419

/-- Every batch of these lengths uses fewer comparisons with presorting,
regardless of the keys, their order and the number of matches. -/
example (xs qs : List Nat) (hx : xs.length = 64) (hq : qs.length = 7) :
    (indexed xs qs).value = (linear xs qs).value ∧
    (indexed xs qs).cost < (linear xs qs).cost := by
  apply cheaper_index
  rw [hx, hq]
  decide

example (xs qs : List Nat) :
    (adaptive xs qs).cost ≤ qs.length * xs.length :=
  (adaptive_spec xs qs).1.trans (min_le_left _ _)
