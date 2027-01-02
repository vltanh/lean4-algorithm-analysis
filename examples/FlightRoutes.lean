module
public import AlgorithmAnalysis.Advanced.RouteCounts
public import AlgorithmAnalysis.Advanced.LayeredTicket
public meta import AlgorithmAnalysis.Advanced.RouteCounts
public meta import AlgorithmAnalysis.Advanced.LayeredTicket

/-! # Flight prices and route multiplicities

The direct fare from 0 to 3 ties the alternative via 2 and both
departures through 1. A loop at 1 gives arbitrarily long walks.
-/
@[expose] public section
namespace FlightRoutes
open AlgorithmAnalysis WalkQueue

def flights : List (Arc (Fin 4)) :=
  [(0,3,7),(0,1,2),(0,1,2),(1,2,2),(0,2,4),(2,3,3),(1,1,3)]

#guard (dijkstra flights 0).value 3 == some 7
#guard (dijkstra flights 3).value 0 == none

def trips := RouteCounts.solve flights 0
#guard trips.value 3 == some (7,⟨4,some 1,some 3⟩)
#guard trips.value 0 == some (0,⟨1,some 0,some 0⟩)

def fares := shortest (rows flights) 0 3 7
#guard fares.value == [7,7,7,7,10,10,13]
#guard fares.cost ≤ bound 7 flights.length
#guard (shortest (rows flights) 3 0 7).value.isEmpty

/- Halving the direct fare rounds down. A zero-length walk cannot
spend the discount, so the source is unreachable in the spent layer. -/
#guard (SparseTicket.offers flights 0 3).value == Closure.Cost.val 3
#guard (SparseTicket.layered flights 0 3).value == Closure.Cost.val 3
#guard (SparseTicket.offers flights 0 0).value == Closure.Cost.inf
#guard (SparseTicket.layered flights 1 1).value == Closure.Cost.val 1

end FlightRoutes
