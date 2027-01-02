module
public import AlgorithmAnalysis.Advanced.Orthogonal
public import AlgorithmAnalysis.Advanced.RectangleMeasure
public meta import AlgorithmAnalysis.Advanced.Orthogonal
public meta import AlgorithmAnalysis.Advanced.RectangleMeasure

/-! # Areas and incidences from the same vertical sweep -/
@[expose] public section
namespace PlaneSweep
open AlgorithmAnalysis SlabSweep RectangleUnion Orthogonal MeasureTheory

/- Duplicate cuts and padding have zero width. Raising the first two
units leaves one uncovered unit at minimum depth zero. -/
def axis := (compress [0,0,2,3,3,3]).value
def status := (Tree.run axis 0 2 1 axis.height 0 (.fill 0)).value.1
def summary := Tree.read axis axis.height 0 status

#guard summary.low == 0 && summary.weight == 1 && summary.total == 2
#guard (Tree.run axis 0 3 0 axis.height 0 status).value.2 == 2

def boxes : List Box := [⟨0,0,3,3⟩,⟨5,4,1,1⟩,⟨3,3,6,3⟩,⟨0,0,3,3⟩]

#guard (area boxes).value == 17
#guard (area boxes).cost ≤ budget (2*boxes.length)
#guard (area [⟨-1000000000,-1000000000,1000000000,1000000000⟩]).value == 4000000000000000000

example : volume (rectangles boxes) = (area boxes).value := area_volume _

def bars : List Horizontal := [⟨-2,4,1⟩,⟨1,4,3⟩,⟨0,0,0⟩]
def probes : List Vertical := [⟨0,-1,4⟩,⟨4,3,1⟩,⟨1,0,5⟩]

#guard (count bars probes).value == 6
#guard (count bars probes).cost ≤ budget (2*bars.length + probes.length)
#guard (count [⟨0,0,0⟩,⟨0,0,0⟩] [⟨0,0,0⟩]).value == 2

example : (count bars probes).value = (intersections bars probes).ncard := by
  apply count_points
  · simp [Separate,bars,List.pairwise_cons,Set.disjoint_left,Horizontal.points]
  · simp [Separate,probes,List.pairwise_cons,Set.disjoint_left,Vertical.points]

end PlaneSweep
