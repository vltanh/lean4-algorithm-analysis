module
public import AlgorithmAnalysis.Graphs.Forests.QuickFind
public import AlgorithmAnalysis.Graphs.Traversal.Rank
public meta import AlgorithmAnalysis.Graphs.Forests.QuickFind
public meta import AlgorithmAnalysis.Graphs.Traversal.Rank

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Disjoint

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def checkEdges {n : ℕ} (es : List (Fin n × Fin n)) : IO Unit := do
  let vs := List.finRange n
  let g : Bucket.Row n := fun x =>
    vs.filter fun y => es.contains (x, y) || es.contains (y, x)
  let connected := Search.reach g
  let quick := QuickFind.build es
  let reps := vs.filter fun x => vs.all fun y => !(connected x y) || decide (x ≤ y)
  ensure (quick.cost == 2 * es.length + n * (n - reps.length)) s!"label reads {es}"
  let bound := 1 + Nat.log 2 n
  let z := stream es (empty _)
  let t := z.value
  ensure (decide (z.cost ≤ 2 * es.length * bound)) s!"stream bound {es}"
  for x in vs do
    let q := find t x
    let root := q.value
    let component := vs.filter (connected x)
    ensure (component.contains root && t.parent root == root && t.size root == component.length)
      s!"root {es} {x}"
    ensure (decide (q.cost ≤ bound) && decide (q.cost ≤ 1 + Nat.log 2 component.length)) s!"read bound {es} {x}"
    let u := compress t x
    ensure (u.cost == q.cost && u.value.2 == root) s!"compress value and cost {es} {x}"
    let path := (List.range q.cost).map fun k => (t.parent^[k]) x
    let v := u.value.1
    for y in vs do
      let r := (find t y).value
      let after := find v y
      let same := QuickFind.connected quick.value x y
      ensure (same.value == connected x y && same.cost == 2) s!"quick-find {es} {x} {y}"
      ensure ((r == root) == connected x y) s!"connectivity {es} {x} {y}"
      ensure (after.value == r && v.size y == t.size y) s!"compression invariant {es} {x} {y}"
      if path.contains y then
        ensure (v.parent y == root && decide (after.cost ≤ 2)) s!"on path {es} {x} {y}"
      else
        ensure (v.parent y == t.parent y) s!"off path {es} {x} {y}"
  let G : EdgeArray n es.length :=
    ⟨fun i => (es.get i).1, fun i => (es.get i).2, fun i => (i.val % 3 : ℕ) - (1 : ℤ)⟩
  let edges := List.finRange es.length
  for order in [edges.reverse ++ edges, Forest.ordered G] do
    let forest := select G order (empty _)
    ensure (forest.value == (Forest.scan G order id).2 &&
      decide (forest.cost ≤ 2 * order.length * bound)) s!"select {es} {order}"

def balance : IO Unit := do
  let es : List (Fin 16 × Fin 16) :=
    [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),
      (1,3),(5,7),(9,11),(13,15),(3,7),(11,15),(7,15)]
  let t := (stream es (empty _)).value
  let first := compress t 0
  let second := find first.value.1 0
  ensure (first.cost == 5 && first.value.2 == 15 && second.cost == 2 && second.value == 15)
    "balanced unions achieve the logarithmic lookup bound"
  checkEdges es
  checkEdges (es ++ es.reverse ++ [(1,1),(2,0),(8,0)])

def main : IO Unit := do
  balance
  for n in [:4] do
    let vs := List.finRange n
    for mask in [:2^(n*n)] do
      let es := vs.flatMap fun x =>
        (vs.filter (fun y => mask.testBit (x.val*n + y.val))).map fun y => (x, y)
      checkEdges es
  IO.println "Disjoint-set, compression and Kruskal checks passed"
