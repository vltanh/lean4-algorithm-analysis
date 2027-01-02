module
public import AlgorithmAnalysis.Graphs.Forests.Rollback
public import AlgorithmAnalysis.Graphs.Forests.Potential
public meta import AlgorithmAnalysis.Graphs.Forests.Rollback
public meta import AlgorithmAnalysis.Graphs.Forests.Potential

/-! # Time intervals and integer differences -/
@[expose] public section
namespace DisjointQueries
open AlgorithmAnalysis.Disjoint

/- Edges have half-open lifetimes. At time 4 the edge from 0 to 1 has
expired, but 1 and 2 still share a component. -/
def roads : List (Rollback.Lifetime (Fin 4)) :=
  [⟨0,4,(0,1)⟩,⟨1,6,(1,2)⟩,⟨3,5,(2,3)⟩,⟨6,8,(0,3)⟩]
def history := (Rollback.solve 3 roads).value
#guard history.map Rollback.State.count == [3,2,2,1,2,3,3,3]
#guard history.map (fun s => (Rollback.connected s 1 3).value) ==
  [false,false,false,true,true,false,false,false]

/- An equation records the second endpoint's value minus the first's.
Representatives can be translated independently. -/
def constraints : List (Potential.Equation (Fin 5)) :=
  [⟨0,1,5⟩,⟨2,1,9⟩,⟨3,4,1⟩]
def result := (Potential.solve constraints).value

#guard (result.bind fun s => (Potential.compare s 0 2).value) == some (-4)
#guard (result.bind fun s => (Potential.compare s 0 4).value) == none
#guard (Potential.solve (constraints ++ [⟨2,0,4⟩])).value.isSome
#guard (Potential.solve (constraints ++ [⟨2,0,5⟩])).value.isNone

end DisjointQueries
