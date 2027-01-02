module
public import AlgorithmAnalysis.DataStructures.Distinct
public import AlgorithmAnalysis.Sequences.Coordinates
public import AlgorithmAnalysis.Sequences.Mo
public import AlgorithmAnalysis.Sequences.MoGrid
public meta import AlgorithmAnalysis.DataStructures.Distinct
public meta import AlgorithmAnalysis.Sequences.Coordinates
public meta import AlgorithmAnalysis.Sequences.Mo
public meta import AlgorithmAnalysis.Sequences.MoGrid

/-! # Move a window or save a prefix index -/
@[expose] public section
namespace OfflineQueries
open AlgorithmAnalysis

/- Equal keys have the same rank. Indices of positions and ranks of
keys are different even when the keys are integers. -/
#guard (Coordinates.compress [4,9,2,4]).value == ([2,4,9],[1,2,0,1])
#guard (Coordinates.compress ([] : List ℕ)).value == ([],[])

/- Reordering pays for both endpoint moves, even when the interval
length stays fixed. Repeated requests can share the same position. -/
#guard (MoGrid.snake 4).cost == 76
#guard (MoGrid.snake 1).cost == 1
#guard (MoGrid.snake 0).cost == 0
#guard (Mo.schedule 2 [(2,4),(0,3),(1,2),(1,2)]).value == [(1,2),(1,2),(0,3),(2,4)]

/- The root for the right boundary stores the last occurrence of
each key in that prefix. The cached total saves a prefix read. -/
def roots := (Distinct.index 5 [1,2,1,3,1]).value
#guard roots.marks == 7
#guard (Distinct.query roots 5 1 4).value == 3
#guard (Distinct.fast roots 1 4).value == 3
#guard (Distinct.fast roots 1 4).cost == 1
#guard (Distinct.fast roots 0 2).value == 2
#guard (Distinct.fast roots 0 2).cost == 0
#guard (Distinct.fast roots 3 3).value == 0

theorem saved_total (xs : List ℕ) (l r : ℕ) (lr : l ≤ r) (hr : r ≤ xs.length) :
    let t := (Distinct.index xs.length xs).value
    (Distinct.fast t l r).value = (Distinct.query t xs.length l r).value := by
  have ok := (Distinct.index_spec xs.length xs le_rfl).1
  exact (ok.fast_spec lr hr le_rfl).1.trans (ok.query_spec lr hr le_rfl).1.symm

end OfflineQueries
