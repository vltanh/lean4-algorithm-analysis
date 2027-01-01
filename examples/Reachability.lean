module
public import AlgorithmAnalysis.Advanced.Tarjan
public meta import AlgorithmAnalysis.Advanced.Tarjan
public import AlgorithmAnalysis.Graphs.Traversal.Postorder
public meta import AlgorithmAnalysis.Graphs.Traversal.Postorder
public import AlgorithmAnalysis.Graphs.Rules.EdgeList
public meta import AlgorithmAnalysis.Graphs.Rules.EdgeList
public import AlgorithmAnalysis.Graphs.Traversal.Routes
public meta import AlgorithmAnalysis.Graphs.Traversal.Routes

@[expose] public section
/-! # Routes from an edge list

Vertices are numbered from 0 through 3. A pair (u,v) records a
directed arc from u to v. The arc (0,1) occurs twice.
-/
open AlgorithmAnalysis AlgorithmAnalysis.EdgeList
namespace Delivery

def roads : Edges 4 := [(0,1), (0,1), (1,2)]
def requests : List (Fin 4 × Fin 4) := [(0,2), (2,0), (3,3)]

#eval rows roads 0
#eval reachable roads 0 2
#eval (batch roads requests).report [.insert, .pop]
#eval (Routes.shortest (rows roads) 0 2).value

#guard rows roads 0 == [1, 1]
#guard (reachable roads 0 2).cost == 4
#guard (batch roads requests).value == [true, false, true]
#guard (batch roads requests).cost .insert == 3
#guard (batch roads requests).cost .pop == 6
#guard (Routes.shortest (rows roads) 0 2).value == some [0, 1, 2]
#guard (Routes.shortest (rows roads) 2 0).value == none

def simple := batch ([(0,1), (1,2)] : Edges 4) requests
#guard simple.value == (batch roads requests).value
#guard simple.cost .insert == 2
#guard simple.cost .pop == 5

/-- Acceptance means that there is a directed path, allowing a path of length zero. -/
example {n : Nat} (edges : Edges n) (s t : Fin n) :
    (reachable edges s t).value = true ↔ Path edges s t :=
  (reachable_spec edges s t).2

/-- One insertion per input occurrence, even if it is duplicated. -/
example {n : Nat} (edges qs : Edges n) :
    (batch edges qs).cost .insert = edges.length ∧
    (batch edges qs).cost .pop ≤ qs.length * (1 + edges.length) :=
  ⟨(batch_spec edges qs).1, (batch_spec edges qs).2.1⟩

/-- Add a return arc, keeping both copies of the road from 0 to 1. -/
def network := rows ((2,1) :: roads)
def onePass := Tarjan.run network
def twoPasses := Postorder.kosaraju network

#eval (List.finRange 4).map onePass.1.label
#eval (List.finRange 4).map twoPasses.value
#guard onePass.1.label 1 == onePass.1.label 2
#guard twoPasses.value 0 != twoPasses.value 1
#guard onePass.2 == 16
#guard twoPasses.cost == 23

/-- Compare the partitions without choosing a common numbering of the components. -/
theorem agree {n : ℕ} (a : Bucket.Row n) (x y : Fin n) :
    (Tarjan.run a).1.label x = (Tarjan.run a).1.label y ↔
      (Postorder.kosaraju a).value x = (Postorder.kosaraju a).value y :=
  ((Tarjan.tarjan a).1 x y).trans ((Postorder.kosaraju_spec a).2 x y).symm

end Delivery
