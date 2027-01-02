module
public import AlgorithmAnalysis.Graphs.Forests.Rollback
public import AlgorithmAnalysis.Graphs.Forests.Potential
public meta import AlgorithmAnalysis.Graphs.Forests.Rollback
public meta import AlgorithmAnalysis.Graphs.Forests.Potential

@[expose] public section
open AlgorithmAnalysis.Disjoint
abbrev V := Fin 3

def words {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => (words xs n).flatMap fun ys => xs.map (·::ys)

def edges : List (V × V) := [(0,1),(1,2),(2,0),(2,2)]

def checkSchedule (es : List (Rollback.Lifetime V)) : IO Unit := do
  let h := 2
  let z := Rollback.solve h es
  let vs := List.finRange 3
  unless z.cost ≤ es.length*(2*h+1)*Rollback.unitCost V && z.value.length == 2^h do
    throw <| IO.userError s!"rollback budget {repr es}"
  for s in z.value, t in [:2^h] do
    let links := es.filter fun e => e.start ≤ t && t < e.stop
    let f := links.foldl (fun f e => fun i =>
      if f i == f e.edge.1 then f e.edge.2 else f i) (id : V → V)
    unless s.count == (vs.map f).eraseDups.length do
      throw <| IO.userError s!"component count {repr es} {t}"
    for i in vs do
      for j in vs do
        let q := Rollback.connected s i j
        unless q.value == (f i == f j) && q.cost ≤ Rollback.unitCost V do
          throw <| IO.userError s!"component {repr es} {t} {i} {j}"

/- Every consistent system in this family admits a solution anchored at 0
with each coordinate in the tested range. Free components admit a unit
translation in either direction. -/
def assignments : List (V → ℤ) :=
  let span : List ℤ := [-3,-2,-1,0,1,2,3]
  span.flatMap fun a => span.map fun b => fun i => if i == 0 then 0 else if i == 1 then a else b

def checkEquations (es : List (Potential.Equation V)) : IO Unit := do
  let valid := assignments.filter fun p => es.all fun e => p e.y - p e.x == e.delta
  let z := Potential.solve es
  unless z.cost ≤ es.length*(2*Potential.budget V) && z.value.isSome == !valid.isEmpty do
    throw <| IO.userError s!"consistency {repr es}"
  if let some s := z.value then
    for i in List.finRange 3 do
      for j in List.finRange 3 do
        let deltas := (valid.map fun p => p j - p i).eraseDups
        let q := Potential.compare s i j
        let expected := if deltas.length == 1 then deltas.head? else none
        unless q.value == expected && q.cost ≤ 2*Potential.budget V do
          throw <| IO.userError s!"potential {repr es} {i} {j} {deltas}"

def main : IO Unit := do
  let intervals := [(0,4),(0,2),(1,3),(2,4),(3,5),(2,2),(4,1)]
  let lifetimes := intervals.flatMap fun (l,r) => edges.map (Rollback.Lifetime.mk l r)
  let eqs := edges.flatMap fun (i,j) => ([-1,0,1] : List ℤ).map (Potential.Equation.mk i j)
  for n in [:4] do
    for es in words lifetimes n do checkSchedule es
    for es in words eqs n do checkEquations es
