module
public import AlgorithmAnalysis.Graphs.Traversal.Travel
public meta import AlgorithmAnalysis.Graphs.Traversal.Travel

/-! # Travel along directed successor edges

The path from 0 enters a cycle at 2. Vertex 5 feeds into the same
cycle at 3, and 6 has a loop of its own.
-/
@[expose] public section
namespace Travel
open AlgorithmAnalysis.Functional

def next : Fin 7 → Fin 7
  | 0 => 1
  | 1 | 4 => 2
  | 2 | 5 => 3
  | 3 => 4
  | _ => 6

def data := (build next).value
#guard (data.label 0).stem == 2
#guard (data.label 0).period == 3
#guard (data.label 5).anchor == 2
#guard (data.label 6).period == 1
#guard (query data 0 4).value == some 4
#guard (query data 5 2).value == some 3
#guard (query data 2 5).value == none
#guard (query data 6 6).value == some 0
#guard (query data 1 6).value == none
#guard (query data 4 3).cost == 4

end Travel
