module
public import AlgorithmAnalysis.Advanced.HeavyIndex
public import AlgorithmAnalysis.Advanced.CentroidPaths
public import AlgorithmAnalysis.Graphs.Forests.MergeTime
public meta import AlgorithmAnalysis.Advanced.HeavyIndex
public meta import AlgorithmAnalysis.Advanced.CentroidPaths
public meta import AlgorithmAnalysis.Graphs.Forests.MergeTime

/-! # Centroids, heavy paths and first connections

In the rooted road tree, the road to vertex 1 ends at a leaf. The
long branch through 2 takes precedence in the heavy path ordering.
-/
@[expose] public section
namespace TreeHierarchy
open AlgorithmAnalysis

def children : Fin 6 → List (Fin 6)
  | 0 => [1,2]
  | 2 => [3,4]
  | 4 => [5]
  | _ => []

def parent : Fin 6 → Fin 6
  | 3 | 4 => 2
  | 5 => 4
  | _ => 0

def layout := HeavyOrder.build children parent 0
def pos := layout.value.atVertex.enter
#guard layout.cost == 32
#guard (List.finRange 6).map pos == [0,5,1,4,2,3]

/- Store the label of each vertex plus one as a factor. -/
def factors := (SegmentTree.build (fun i => [1,3,5,6,4,2][i]?.getD 1) 3 0).value
#guard (ChainQueries.solve layout.value.index (pos 2) 3 factors (pos 5)).1 == 3*5*6
#guard (ChainQueries.solve layout.value.index (pos 0) 3 factors (pos 3)).1 == 1*3*4

def tree := (SubtreeIndex.traverse children 6 [0] 0).value.shape
def roads : Reroot.Forest := match tree with
  | .nil => .nil
  | .cons l _ => l

def plan := (Reroot.Centroid.build roads).value
def paths (k : ℤ) := Reroot.Centroid.evaluate k (Reroot.Centroid.levels roads) plan
#guard (paths 2).value == 5
#guard (paths 4).value == 1
#guard (paths 5).value == 0

/- The road to 1 is repeated. It spends a day but creates no merge.
Vertex 6 is isolated. -/
open Disjoint.Reconstruction
def events : List (Fin 7 × Fin 7) := [(0,1),(2,4),(1,0),(4,5),(0,2),(2,3)]
def history := (build events).value
#guard (query history 1 5).value == some 5
#guard (query history 3 5).value == some 6
#guard (query history 6 6).value == some 0
#guard (query history 2 6).value == none

end TreeHierarchy
