module
public import AlgorithmAnalysis.DataStructures.Reroot
public import AlgorithmAnalysis.DataStructures.Subtree
public import AlgorithmAnalysis.DataStructures.Traversal
public import AlgorithmAnalysis.DataStructures.TreeMatching
public import AlgorithmAnalysis.DataStructures.TreeMetrics
public meta import AlgorithmAnalysis.DataStructures.Reroot
public meta import AlgorithmAnalysis.DataStructures.Subtree
public meta import AlgorithmAnalysis.DataStructures.Traversal
public meta import AlgorithmAnalysis.DataStructures.TreeMatching
public meta import AlgorithmAnalysis.DataStructures.TreeMetrics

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

/- In the child and sibling representation the root is implicit.
One child has a child of its own. The other child is a leaf. -/
def tree : Reroot.Forest := .cons (.cons .nil .nil) (.cons .nil .nil)
#guard (Reroot.solve tree).value == [4,4,6,6]
#guard (Reroot.solve tree).cost == 6
#guard (Reroot.solve .nil).value == [0]
#guard (Reroot.intervals tree).value == [(0,2),(1,2),(2,3)]
#guard (TreeMatching.matchDP tree).value == (1,2)
#guard (TreeMatching.coverDP tree).value == (2,1)

end TreePaths
