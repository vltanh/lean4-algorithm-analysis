module
public import AlgorithmAnalysis.Advanced.PointLocation
public meta import AlgorithmAnalysis.Advanced.PointLocation

/-! # Counting and locating lattice points -/
@[expose] public section
namespace LatticePoints
open AlgorithmAnalysis AlgorithmAnalysis.Lattice Taxicab

/- The notch at C makes the polygon concave. The two pieces lie on
opposite sides of AC. -/
def A : Point := (-2,-2)
def B : Point := (4,-2)
def C : Point := (0,0)
def D : Point := (-2,4)
def points := [A,B,C,D]
def region := closed C A B ∪ closed A C D

theorem tiling : Triangulates (outline points) region :=
  quadrilateral (a := A) (b := B) (c := C) (d := D) (by decide) (by decide)

#guard (shoelace points).value == 24
#guard (latticePoints points).value == (5,16)
#guard (latticePoints points).cost == 8
#guard (latticePoints points.reverse).value == (5,16)

example : (interior (outline points) region).ncard = 5 := by
  rw [← show (latticePoints points).value.1 = (interior (outline points) region).ncard
    from congrArg Prod.fst (latticePoints_spec (.inl tiling))]
  simp only [latticePoints, Measured.bind, Measured.map, Measured.reprice, boundary_value]
  decide

/- A point on the internal diagonal is strictly inside. The point
(2,-1) is on BC. A ray through the height of C uses the lower endpoint
of each incident edge. -/
#guard (PointLocation.locate points (-1,-1)).value == .inside
#guard (PointLocation.locate points (2,-1)).value == .boundary
#guard (PointLocation.locate points C).value == .boundary
#guard (PointLocation.locate points (1,1)).value == .outside
#guard (PointLocation.locate points (-1,0)).value == .inside

example : (-1,-1) ∈ interior (outline points) region :=
  (PointLocation.locate_spec (ps := points) (.inl tiling) _).2.1.mp (by decide)

end LatticePoints
