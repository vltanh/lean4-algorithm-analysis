module
public import AlgorithmAnalysis.Advanced.Taxicab
public meta import AlgorithmAnalysis.Advanced.Taxicab

/-! # Manhattan diameter and signed double area -/
@[expose] public section
namespace Plane
open AlgorithmAnalysis

/- The first extremum uses projected coordinates. The signed area
reverses sign when the vertices are traversed in reverse order. -/
#guard (Taxicab.diameter [(-5,3),(2,4),(1,-5)]).value == 14
#guard (Taxicab.shoelace [(0,0),(3,0),(0,2)]).value == 6
#guard (Taxicab.shoelace [(0,2),(3,0),(0,0)]).value == -6

#eval Taxicab.diameter [(-5,3),(2,4),(1,-5)]

end Plane
