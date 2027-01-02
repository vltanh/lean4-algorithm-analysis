module
public import AlgorithmAnalysis.Advanced.Calipers
public meta import AlgorithmAnalysis.Advanced.Calipers

/-! # Integer hulls, sums and diameters -/
@[expose] public section
namespace HullQueries
open AlgorithmAnalysis AlgorithmAnalysis.ConvexChains
open scoped Pointwise

def corners : List Taxicab.Point := [(0,0),(5,0),(5,2),(0,2),(5,2),(0,1)]
def rectangle := (prepare (1,1) corners).value
def triangle : Hull := (prepare (-2,0) [(0,0),(0,3)]).value

#guard rectangle.lower.nodes == [(0,0),(5,0),(5,2)]
#guard rectangle.upper.nodes == [(5,2),(0,2),(0,1),(0,0)]
#guard (minkowski rectangle triangle).value.lower.nodes == [(-2,0),(3,0),(5,0),(5,2),(5,5)]
#guard (minkowski rectangle triangle).cost == rectangle.edges + triangle.edges

example : body (minkowski rectangle triangle).value.nodes =
    body ((1,1)::corners) + body [(-2,0),(0,0),(0,3)] :=
  (sumSites_spec (1,1) corners (-2,0) [(0,0),(0,3)]).2

#guard (farthest rectangle).cost == 2*rectangle.edges
#guard (diameter (1,1) corners).value == ((0,0),(5,2))
#guard (indexed (1,1) (5,5) corners).value == (2,1)
#guard (indexed (5,5) (5,5) [(5,5)]).value == (0,1)

example : Longest ((1,1)::corners) (farthest rectangle).value :=
  farthest_prepared (prepare_spec _ _)

end HullQueries
