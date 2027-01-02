module
public import AlgorithmAnalysis.Advanced.Knuth
public import AlgorithmAnalysis.DynamicProgramming.AdjacentMerge
public import AlgorithmAnalysis.DynamicProgramming.SquarePartition
public meta import AlgorithmAnalysis.Advanced.Knuth
public meta import AlgorithmAnalysis.DynamicProgramming.AdjacentMerge
public meta import AlgorithmAnalysis.DynamicProgramming.SquarePartition

/-! # Ordered minima and partitions -/
@[expose] public section
namespace MonotoneTables
open AlgorithmAnalysis

/- Each row has a tie between adjacent columns. -/
def valley (i j : ℕ) : ℤ := (2*(j : ℤ) - (2*i+1))^2
#guard (MonotoneRows.solve valley 4 4).value == [(0,1),(1,1),(2,1),(3,1)]
#guard (MonotoneRows.solve (MonotoneRows.falling 4) 4 4).cost == 16

/- For two blocks, the split after 3 gives 6²+4². For three blocks,
split after 2 and 3 to get 3²+3²+4². -/
def costs (k : ℕ) := (SquarePartition.solve [1,2,3,4] k).value
#guard (List.range 6).map costs == [none,some 100,some 52,some 34,some 30,none]
#guard (SquarePartition.solve [] 0).value == some 0
#guard (SquarePartition.solve [0,0,0] 2).value == some 0

example (xs : List ℕ) : (SquarePartition.solve xs (xs.length+1)).value = none :=
  (SquarePartition.solve_spec xs _).2.1.mpr (.inl (Nat.lt_succ_self _))

/- A constant charge of zero ties all split positions. The first wins. -/
#guard (KnuthTable.solve (fun _ _ => 0 : KnuthTable.Weight ℕ) 8).value == (0,0)

/- A successful search at the root uses one comparison. For equal
unit weights the middle of three keys gives total cost 5. -/
#guard (Knuth.solve (fun i => (i : ℚ)) 3).value == (1,5)
#guard (Knuth.solve (fun i => (i : ℚ)) 3).cost == 9

/- The leftmost neighboring pairs give successive costs 30, 60 and 100. -/
#guard (AdjacentMerge.solve [10,20,30,40]).value == 190
#guard (AdjacentMerge.solve [5,0,5]).value == 15
#guard (AdjacentMerge.solve [8]).value == 0
#guard (AdjacentMerge.solve []).cost == 0

/- Each proper prefix and suffix isolates the heavy endpoint. The
whole interval has to test all six splits. -/
#guard AdjacentMerge.heavyEnds 5 == [26,1,1,1,1,1,26]
#guard (AdjacentMerge.solve (AdjacentMerge.heavyEnds 5)).cost == 46

end MonotoneTables
