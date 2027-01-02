module
public import AlgorithmAnalysis.Graphs.Traversal.DominatorTree
public meta import AlgorithmAnalysis.Graphs.Traversal.DominatorTree

@[expose] public section
open AlgorithmAnalysis Condensation

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ys := subsets xs; ys ++ ys.map (x::·)

abbrev Vertex := Fin 3
def nodes := List.finRange 3

/- Explicit state exploration over endpoint and collected labels. -/
def expand (es : Edges 3) (st : List (Vertex × List Vertex)) :=
  (st ++ st.flatMap fun (x,seen) =>
    es.filterMap fun (u,v) => if x == u then some (v,((v::seen).eraseDups).mergeSort) else none
  ).eraseDups

def simple (g : Bucket.Row 3) : ℕ → Vertex → List Vertex → List (List Vertex)
  | 0,x,l => [x::l]
  | k+1,x,l => (x::l)::((g x).filter fun y => y ∉ x::l).flatMap (fun y => simple g k y (x::l))

def check (es : Edges 3) : IO Unit := do
  let z := (expand es)^[3*2^3] (nodes.map (fun x => (x,[x])))
  let weight := fun x : Vertex => x.val+1
  let score := collect es weight
  let prizes := z.map fun (_,seen) => (seen.map weight).sum
  unless score.value == prizes.max?.getD 0 && score.cost == 21+6*es.length do
    throw <| IO.userError s!"condensation {es} {score.value}"
  let g := adj es
  let byStart := fun r => simple g 2 r []
  let reach := fun r t => (byStart r).any (fun l => l.head? == some t)
  let f := (splitGraph es).value.root
  for s in nodes do
    let paths := byStart s
    let tree := Dominance.solve g s
    let dom := fun t => nodes.filter fun x =>
      paths.all fun l => l.head? != some t || x ∈ l
    for t in nodes do
      unless (f s == f t) == (reach s t && reach t s) do
        throw <| IO.userError s!"strong components {es} {s} {t}"
      let expected := if s == t then some s else if !reach s t then none else
        ((dom t).erase t).find? fun x => ((dom t).erase t).all (· ∈ dom x)
      unless tree.value t == expected && tree.cost ≤ 4*(1+es.length)+9 do
        throw <| IO.userError s!"immediate dominator {es} {s} {t} {expected}"

def main : IO Unit := do
  for es in subsets (nodes.flatMap fun x => nodes.map (x,·)) do check es
  check [(0,1),(0,1),(1,2),(1,2),(2,0)]
