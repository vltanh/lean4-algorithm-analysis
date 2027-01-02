module
public import AlgorithmAnalysis.Sequences.PileBounds
public import AlgorithmAnalysis.DynamicProgramming.Machines
public meta import AlgorithmAnalysis.Sequences.PileBounds
public meta import AlgorithmAnalysis.DynamicProgramming.Machines

/-! # Building and reusing chains -/
@[expose] public section
namespace GreedyChains
open AlgorithmAnalysis

/- Each pile lists its most recent key first, paired with the input position.
Equal tops need separate piles. The nondecreasing witness runs forward. -/
def piles := Towers.solve [4,4,3,3,2]
#eval piles
#guard piles.value.1 == [[(2,4),(3,2),(4,0)],[(3,3),(4,1)]]
#guard piles.value.2 == [(3,2),(3,3)]
#guard (Towers.solve [1,1,1]).value.1.length == 3
#guard (Towers.solve [7,5,1]).value.1.length == 1
#guard (Towers.solve [0,0,2,1,0]).cost == 7
#guard (Towers.solve [2,1,0,0,0]).cost == 5

/- Reserving [4,5) on the machine that finishes at 4 leaves the machine
that finishes at 2 available for [2,6). -/
def bookings := [(2,6),(0,4),(1,7),(4,5),(0,2)]
def plan := Machines.solve Prod.fst Prod.snd 2 bookings
#eval plan.report [.compare,.cell,.addition,.link]
#guard plan.value == [[(0,2),(2,6)],[(0,4),(4,5)]]
#guard plan.cost .link == 4
#guard (Machines.solve Prod.fst Prod.snd 3 bookings).value.flatten.length == 5
#guard (Machines.solve Prod.fst Prod.snd 0 bookings).value == []

end GreedyChains
