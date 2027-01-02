module
public import AlgorithmAnalysis.DynamicProgramming.Domino
public import AlgorithmAnalysis.DynamicProgramming.Elevator
public import AlgorithmAnalysis.DynamicProgramming.HamiltonianPaths
public import AlgorithmAnalysis.DynamicProgramming.PerfectMatching
public meta import AlgorithmAnalysis.DynamicProgramming.Domino
public meta import AlgorithmAnalysis.DynamicProgramming.Elevator
public meta import AlgorithmAnalysis.DynamicProgramming.HamiltonianPaths
public meta import AlgorithmAnalysis.DynamicProgramming.PerfectMatching

/-! # Different questions on the same subset table -/
@[expose] public section
namespace SubsetTables
open AlgorithmAnalysis

/- The diagonal is forbidden. On three labels the legal assignments
are exactly the cyclic permutations without a fixed point. -/
def different : PerfectMatching.Matrix 3 := fun i j => i != j
#guard (PerfectMatching.count different).value == 2
#guard (PerfectMatching.count different).cost == 12
#guard (PerfectMatching.count (n:=0) (fun _ _ => false)).value == 1
#guard (PerfectMatching.count (n:=4) (fun i j => i.val < j.val)).value == 0

/- With start 0 and destination 3, the orders of the intermediate
vertices are 1,2 and 2,1. Parallel arcs give the first order more weight. -/
def flights : HamiltonianPaths.Arcs 3 := fun i j =>
  if i = 0 && j = 1 then 3 else 1
#guard (HamiltonianPaths.count flights 0 3).value == 4
#guard (HamiltonianPaths.count flights 0 3).cost == 48
#guard (HamiltonianPaths.count flights 0 0).value == 0
#guard (HamiltonianPaths.count (n:=0) (fun _ _ => 0) 0 0).value == 1

/- The groups [0,2] and [1,3] reach capacity exactly. Passenger
identities matter even when several weights coincide. -/
def weight : Fin 4 → ℕ := fun i => #[4,8,6,2][i.val]'i.isLt
def plan := Elevator.solve 10 weight
#guard plan.value.map (·.rides) == some 2
#guard plan.cost == 32
#guard (Elevator.solve 7 weight).value.isNone
#guard (Elevator.solve 0 (n:=3) (fun _ => 0)).value.map (·.rides) == some 1
#guard (Elevator.solve 0 (n:=0) (fun _ => 0)).value.map (·.rides) == some 0

theorem compare (p : Elevator.Plan 4) (chosen : plan.value = some p)
    (groups : List (List (Fin 4))) (ok : Elevator.Packing 10 weight groups) :
    p.rides ≤ groups.length :=
  (Elevator.minimum 10 weight chosen).2 groups ok

/- The shorter dimension is a better profile width. The tiling
count is the same in either orientation. -/
#guard (Domino.count 4 2).value == 5
#guard (Domino.count 2 4).value == 5
#guard (Domino.count 4 2).cost == 32
#guard (Domino.count 2 4).cost == 128
#guard (Domino.count 4 4).value == 36
#guard (Domino.count 3 3).value == 0
#guard (Domino.count 5 0).value == 1

end SubsetTables
