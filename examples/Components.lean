module
public import AlgorithmAnalysis.Graphs.Traversal.DominatorTree
public meta import AlgorithmAnalysis.Graphs.Traversal.DominatorTree

/-! # Shared paths through a directed graph

The cycle through 1 and 2 can be toured before taking either branch
to 5. Vertex 6 is unreachable from 0 but can start a collecting walk.
-/
@[expose] public section
namespace Components
open AlgorithmAnalysis Condensation

def roads : Edges 7 :=
  [(0,1),(1,2),(2,1),(1,3),(2,4),(3,5),(4,5),(6,6)]
def coins (x : Fin 7) := x.val+1
def parts := (splitGraph roads).value
#guard parts.root 1 == parts.root 2
#guard parts.root 3 != parts.root 4
#guard (collect roads coins).value == 17
#guard (collect roads coins).cost == 97

def tree := Dominance.solve (adj roads) 0
#guard (List.finRange 7).map tree.value ==
  [some 0,some 0,some 1,some 1,some 2,some 1,none]
#guard tree.cost ≤ 121

end Components
