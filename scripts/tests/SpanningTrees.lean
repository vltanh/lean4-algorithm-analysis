module
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
public import AlgorithmAnalysis.Graphs.Forests.SecondBest
public import AlgorithmAnalysis.Graphs.Forests.Arborescence
public meta import AlgorithmAnalysis.Graphs.Forests.SecondBest
public meta import AlgorithmAnalysis.Graphs.Forests.Arborescence

@[expose] public section
open AlgorithmAnalysis
variable {n m : ℕ}

/- The reference repeatedly relaxes reachability over an explicit
subset, treating the arcs as directed or undirected as requested. -/
def covers (g : EdgeArray n m) (directed : Bool) (r : Fin n) (es : List (Fin m)) : Bool :=
  let step := fun seen : List (Fin n) =>
    es.foldl (fun acc e =>
      if acc.contains (g.x e) && !(acc.contains (g.y e)) then g.y e :: acc
      else if !directed && acc.contains (g.y e) && !(acc.contains (g.x e)) then g.x e :: acc
      else acc) seen
  ((List.range n).foldl (fun s _ => step s) [r]).length == n

def check (g : EdgeArray n m) (r : Fin n) : IO Unit := do
  let all := List.finRange m
  let sets := all.sublists.filter (fun l => l.length+1 == n)
  let weights := fun l : List (Fin m) => (l.map g.w).sum
  let inputs := (List.ofFn g.x,List.ofFn g.y,List.ofFn g.w,r)
  let directed := sets.filter (covers g true r)
  let d := Arborescence.solve g r
  let chosen := d.value.map fun p => all.filter p
  unless chosen.map weights == (directed.map weights).min? && chosen.all directed.contains &&
      d.cost ≤ m + 2*n*Arborescence.roundCost n m do
    throw <| IO.userError s!"arborescence {inputs} {chosen}"
  let trees := sets.filter (covers g false r)
  let costs := (trees.map weights).mergeSort.eraseDups
  let u := Spanning.solve g
  let read := fun t : Spanning.Edges m => all.filter (fun i => decide (i ∈ t))
  let pairs := u.value.map fun (t,s) => (read t,s.map read)
  let actual := pairs.map fun (a,b) => (weights a,b.map weights)
  unless actual == costs.head?.map (fun v => (v,costs[1]?)) &&
      pairs.all (fun (a,b) => trees.contains a && b.all trees.contains) &&
      u.cost ≤ Spanning.budget n m do
    throw <| IO.userError s!"strict tree weights {inputs} {costs} {pairs}"

def main : IO Unit := do
  let x : Fin 5 → Fin 3 := ![0,0,1,2,1]
  let y : Fin 5 → Fin 3 := ![1,1,2,0,0]
  for mask in List.range 32 do
    let g : EdgeArray 3 5 := ⟨x,y,fun i => if mask.testBit i.val then -1 else 2⟩
    for r in List.finRange 3 do check g r
  for mask in List.range 32 do
    let g : EdgeArray 3 5 := ⟨x,fun i => if mask.testBit i.val then y i else x i,
      ![3,-1,0,-4,1]⟩
    for r in List.finRange 3 do check g r
  for r in List.finRange 4 do
    check (m := 7) ⟨![0,0,1,2,1,2,3],![1,2,2,1,3,3,2],![6,9,-2,-3,5,1,-4]⟩ r
  check (n := 1) (m := 0) ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩ 0
  check (n := 2) (m := 0) ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩ 1
