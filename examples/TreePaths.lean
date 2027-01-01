module
public import AlgorithmAnalysis.DataStructures.TreeMetrics
public import AlgorithmAnalysis.DataStructures.Traversal
public meta import AlgorithmAnalysis.DataStructures.TreeMetrics
public meta import AlgorithmAnalysis.DataStructures.Traversal

/-! # Where does a longest path go?

The root has one child. Both endpoints of the longest path lie in that
child's subtree. The labels coincide, so they cannot identify the endpoints.
-/
@[expose] public section
namespace TreePaths
open AlgorithmAnalysis SearchTree.Tree TreeMetrics

def fork := node (node (spine "x" 2) "x" (spine "x" 2)) "x" empty
def chain := spine "x" 6

#eval Traversal.levelOrder fork
#eval measure fork
#eval rescan fork
#eval rescan chain

#guard (measure fork).value.depth == 4
#guard (diameter fork).value == 4
#guard !(measure fork).value.balanced
#guard (diameter fork).cost == (diameter chain).cost
#guard (rescan fork).cost == 17
#guard (rescan chain).cost == 21

theorem same_answer (t : SearchTree.Tree α) : (diameter t).value = (rescan t).value :=
  (rescan_exact t).1.symm

end TreePaths
