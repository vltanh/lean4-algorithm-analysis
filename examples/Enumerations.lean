module
public import AlgorithmAnalysis.Graphs.Traversal.BronKerbosch
public import AlgorithmAnalysis.Advanced.DeBruijn
public meta import AlgorithmAnalysis.Graphs.Traversal.BronKerbosch
public meta import AlgorithmAnalysis.Advanced.DeBruijn

/-! # Maximal cliques and overlapping words -/
@[expose] public section
namespace Enumerations
open AlgorithmAnalysis

/- The triangle and the edge leaving it are maximal. The isolated
vertex also gives a maximal singleton. -/
def graph (x y : Fin 5) := decide (x ≠ y ∧
  (x.val < 3 ∧ y.val < 3 ∨ x=2 ∧ y=3 ∨ x=3 ∧ y=2))

def cliques := (BronKerbosch.solve graph).value
#guard cliques.length == 3
#guard ({0,1,2} : Finset (Fin 5)) ∈ cliques
#guard ({2,3} : Finset (Fin 5)) ∈ cliques
#guard ({4} : Finset (Fin 5)) ∈ cliques

/- Starting at 00, each appended bit completes a binary word of
length three. The last symbols return to the starting vertex. -/
def bits := DeBruijn.solve 2 (0 : Fin 2)
#guard bits.value == [0,0,0,1,0,1,1,1,0,0]
#guard bits.cost == 17
#guard (DeBruijn.windows 2 bits.value).Nodup

end Enumerations
