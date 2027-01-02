module
public import AlgorithmAnalysis.Advanced.Tarjan
public import AlgorithmAnalysis.Graphs.Paths.Discount
public import AlgorithmAnalysis.Graphs.Rules.EdgeList
public import AlgorithmAnalysis.Graphs.Traversal.Flood
public import AlgorithmAnalysis.Graphs.Traversal.Postorder
public import AlgorithmAnalysis.Graphs.Traversal.Routes
public meta import AlgorithmAnalysis.Advanced.Tarjan
public meta import AlgorithmAnalysis.Graphs.Paths.Discount
public meta import AlgorithmAnalysis.Graphs.Rules.EdgeList
public meta import AlgorithmAnalysis.Graphs.Traversal.Flood
public meta import AlgorithmAnalysis.Graphs.Traversal.Postorder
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

/- The blocked middle column separates the grid. Cells that are
blocked carry no component label. -/
def rooms := Flood.labels 3 (fun x : Fin 6 => decide (x.val % 3 ≠ 1))
#guard rooms.value[0] == rooms.value[3]
#guard rooms.value[2] != rooms.value[3]
#guard rooms.value[1] == none
#guard rooms.cost == 16

#guard (Flood.rooms 3 (fun x : Fin 6 => decide (x.val % 3 ≠ 1))).value == 2
#guard (Flood.rooms 1 (fun _ : Fin 4 => true)).value == 1
#guard (Flood.rooms 3 (fun _ : Fin 6 => false)).value == 0
#guard (Flood.rooms 0 (fun _ : Fin 0 => true)).value == 0

/- A half-price ticket discounts exactly one leg. A missing route
and a reachable negative cycle give different kinds of infinity. -/
def fares : Closure.Input 3 := fun u v =>
  if u=0 ∧ v=1 then some 9 else if u=1 ∧ v=2 then some 3 else none
def sale := Discount.ticket fares 0 2 [(0,1,9),(1,2,3)]
#guard sale.cost == 29
#guard decide (sale.value = .val 7)
#guard decide ((Discount.ticket fares 2 0 [(0,1,9),(1,2,3)]).value = .inf)
def loop : Closure.Input 1 := fun _ _ => some (-1)
#guard decide ((Discount.ticket loop 0 0 [(0,0,-1)]).value = .neg)

end Delivery
