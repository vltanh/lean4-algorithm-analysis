module
public import AlgorithmAnalysis.Advanced.OfflineLCA
public import AlgorithmAnalysis.Advanced.TreeDifference
public import AlgorithmAnalysis.Advanced.TreeIsomorphism
public import AlgorithmAnalysis.Advanced.VirtualParents
public import AlgorithmAnalysis.DataStructures.MatchingEdges
public import AlgorithmAnalysis.DataStructures.RerootProduct
public import AlgorithmAnalysis.DataStructures.SmallToLarge
public import AlgorithmAnalysis.DataStructures.TreeSweep
public meta import AlgorithmAnalysis.Advanced.OfflineLCA
public meta import AlgorithmAnalysis.Advanced.TreeDifference
public meta import AlgorithmAnalysis.Advanced.TreeIsomorphism
public meta import AlgorithmAnalysis.Advanced.VirtualParents
public meta import AlgorithmAnalysis.DataStructures.MatchingEdges
public meta import AlgorithmAnalysis.DataStructures.RerootProduct
public meta import AlgorithmAnalysis.DataStructures.SmallToLarge
public meta import AlgorithmAnalysis.DataStructures.TreeSweep

/-! # From child lists to path and subtree queries

The leaves at 2 and 3 share parent 1. Vertex 5 lies below the other
child of the root. Vertices happen to be numbered in preorder.
-/
@[expose] public section
namespace TreeQueries
open AlgorithmAnalysis

def children : Fin 6 → List (Fin 6)
  | 0 => [1,4]
  | 1 => [2,3]
  | 4 => [5]
  | _ => []

def parent : Fin 6 → Fin 6
  | 2 | 3 => 1
  | 5 => 4
  | _ => 0

def depth : Fin 6 → ℕ
  | 0 => 0
  | 1 | 4 => 1
  | _ => 2

def order : ℕ → Fin 6 := fun i => ⟨i%6,by omega⟩
def visit := SubtreeIndex.traverse children 6 [0] 0
def schedule := visit.value.emit []
def shape := visit.value.shape
def tour := (Lifting.preorder children 0).value

#guard visit.cost == 6
#guard (schedule.map SubtreeIndex.Entry.hi) == [6,4,3,4,6,6]
#guard (List.finRange 6).map tour.leave == [6,4,3,4,6,6]

/- Increase the weight of leaf 3, and read the sum over parent 1.
The saved root supports the same query on the original weights. -/
def weights := (SubtreeIndex.build schedule (fun v => (v.val : ℤ))).value
def updated := SubtreeIndex.change weights ⟨(3 : Fin 6),3,4⟩ 7
def subtree : SubtreeIndex.Entry (Fin 6) := ⟨1,1,4⟩
#guard (SubtreeIndex.subtree weights subtree).value == 6
#guard (SubtreeIndex.subtree updated.value subtree).value == 13
#guard (SubtreeIndex.subtree updated.value subtree).cost == 2

/- Requests are grouped by the endpoint with earlier preorder time.
Both marked leaves 2 and 3 are in the subtree rooted at 1. -/
def buckets : OfflineLCA.Buckets 6
  | 2 => [2,3,5]
  | 3 => [4]
  | _ => []

#guard (OfflineLCA.solve parent order buckets).value ==
  [(5,[]),(4,[]),(3,[0]),(2,[2,1,0]),(1,[]),(0,[])]

def table := (Lifting.build parent 3).value
#guard (VirtualTree.solve parent depth table tour order [3,5,2,3]).value ==
  [(0,none),(1,some 0),(2,some 1),(3,some 1),(5,some 0)]

def counts := TreeDifference.index parent depth 0 tour [(2,3),(3,5),(2,2)]
#guard (List.finRange 6).map (fun v => (TreeDifference.lookup tour counts.value v).value) ==
  [1,2,2,2,1,1]

/- `shape` includes the root as a vertex. The ordered forest routines
take the children of that root as their input. -/
def tree : Reroot.Forest := match shape with
  | .cons l _ => l
  | .nil => .nil

#guard (TreeMatching.reconstruct tree).value.length == 2
#guard (Reroot.Sweep.diameter tree).value.2.2 == 4
#guard (Reroot.Sweep.diameter tree).cost == 10
#guard (SmallToLarge.solve (fun i => i%3) shape).value == [3,3,1,1,2,1]

def mirror : Reroot.Forest :=
  .cons (.cons .nil .nil) (.cons (.cons .nil (.cons .nil .nil)) .nil)
#guard (TreeIsomorphism.code tree).value == (TreeIsomorphism.code mirror).value
#guard (TreeIsomorphism.code tree).value.length == 5

/- The message and final answer both include the local factor.
The product is independent of the chosen root in a commutative monoid. -/
def products := Reroot.Product.solve (fun i _ a => (i+2)*a) (fun i a => (i+2)*a) tree
#guard products.value == List.replicate 6 5040
#guard products.cost == 41

example (t : Reroot.Forest) (xs : List TreeMatching.Edge)
    (sub : xs ⊆ TreeMatching.edges t 0 1) (dj : (TreeMatching.ends xs).Nodup) :
    xs.length ≤ (TreeMatching.reconstruct t).value.length :=
  TreeMatching.maximum t xs sub dj

end TreeQueries
