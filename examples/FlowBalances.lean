module
public import AlgorithmAnalysis.Graphs.Flow.MinCost
public import AlgorithmAnalysis.Graphs.Flow.Circulation
public meta import AlgorithmAnalysis.Graphs.Flow.MinCost
public meta import AlgorithmAnalysis.Graphs.Flow.Circulation

/-! # Sending parcels and balancing a circulation -/
@[expose] public section
namespace FlowBalances
open AlgorithmAnalysis

/- One parcel takes the cheap arc from 1 to 2. With a parcel on each
branch the arc must stay empty. The negative loop pays at either volume. -/
def quotes : MinCost.Network 4 6 where
  x := ![0,0,1,1,2,2]
  y := ![1,2,2,3,3,2]
  w := ![0,2,-7,3,1,-1]
  cap := ![1,1,1,1,1,3]

def ship (k : ℕ) := MinCost.deliver quotes 0 3 k

#guard (ship 1).value.map List.ofFn == some [1,0,1,0,1,3]
#guard (ship 1).value.map (MinCost.value quotes) == some (-9)
#guard (ship 2).value.map List.ofFn == some [1,1,0,1,1,3]
#guard (ship 2).value.map (MinCost.value quotes) == some 3
#guard (ship 3).value.isNone

/- The compulsory outflow at 0 must return through 2. -/
def lower : Flow.Mat 3 := ![![0,2,0],![0,0,0],![0,0,0]]
def upper (c : ℤ) : Flow.Mat 3 := ![![0,2,0],![0,0,3],![c,0,0]]

#guard (Circulation.solve lower (upper 1)).value.isNone
#guard (Circulation.solve lower (upper 2)).value.map (fun f => (f 1 2,f 2 0)) ==
  some (2,2)

end FlowBalances
