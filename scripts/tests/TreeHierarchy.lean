module
public import AlgorithmAnalysis.Advanced.HeavyIndex
public import AlgorithmAnalysis.Advanced.CentroidPaths
public import AlgorithmAnalysis.Graphs.Forests.MergeTime
public meta import AlgorithmAnalysis.Advanced.HeavyIndex
public meta import AlgorithmAnalysis.Advanced.CentroidPaths
public meta import AlgorithmAnalysis.Graphs.Forests.MergeTime

@[expose] public section
open AlgorithmAnalysis

local instance : Monoid (List ℕ) where
  one := []
  mul := List.append
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

def chain {n : ℕ} (p : Lifting.Row n) : ℕ → Fin n → List (Fin n)
  | 0,x => [x]
  | k+1,x => if p x == x then [x] else x::chain p k (p x)

def checkTree (n : ℕ) (p : Lifting.Row (n+1)) : IO Unit := do
  let vs := List.finRange (n+1)
  let row := fun x => (vs.filter fun y => y != 0 && p y == x).reverse
  let idx := HeavyOrder.build row p 0
  let pos := idx.value.atVertex.enter
  let order := vs.mergeSort (fun x y => pos x ≤ pos y)
  let h := Nat.clog 2 (n+1)
  let tree := (SegmentTree.build (fun i => [((order[i]?).getD 0).val]) h 0).value
  unless order.map pos == List.range (n+1) && idx.cost ≤ 6*(n+1)-1 do
    throw <| IO.userError s!"heavy order {vs.map p}"
  for x in vs do
    let path := chain p n x
    for y in path do
      let result := ChainQueries.solve idx.value.index (pos y) h tree (pos x)
      let route := ((path.takeWhile (· != y)) ++ [y]).reverse
      unless result.1 == route.map Fin.val && result.2 ≤ Nat.log 2 (n+2)*(2*h+1) do
        throw <| IO.userError s!"path {vs.map p} {x} {y}"
  let t := match (SubtreeIndex.traverse row (n+1) [0] 0).value.shape with
    | .nil => Reroot.Forest.nil
    | .cons l _ => l
  let ps := Reroot.Sweep.vertices t
  let ds := ps.flatMap fun x => (ps.filter (· != x)).map (Reroot.dist x)
  for d in List.range (n+2) do
    let r := Reroot.Centroid.countPaths t d
    unless r.value*2 == ds.count (d : ℤ) &&
        r.cost ≤ 4*Reroot.Centroid.levels t*(n+1) do
      throw <| IO.userError s!"centroid {vs.map p} {d}"

def parents : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n+1 => (parents n).flatMap fun ps => (List.range (n+1)).map (fun i => ps ++ [i])

abbrev V := Fin 3
def streams : ℕ → List (List (V × V))
  | 0 => [[]]
  | k+1 => (streams k).flatMap fun es =>
    (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => (x,y)::es

def checkEvents (es : List (V × V)) : IO Unit := do
  let idx := Disjoint.Reconstruction.build es
  unless idx.cost ≤ 2 * es.length * Disjoint.Reconstruction.budget V do
    throw <| IO.userError s!"construction cost {es}"
  let vs := List.finRange 3
  let prefixes := (List.range (es.length+1)).map fun k =>
    (es.take k).foldl (fun f e => fun i => if f i == f e.1 then f e.2 else f i) (id : V → V)
  for x in vs do
    for y in vs do
      let q := Disjoint.Reconstruction.query idx.value x y
      unless q.value == prefixes.findIdx? (fun f => f x == f y) && q.cost ≤ 6 do
        throw <| IO.userError s!"merge time {es} {x} {y}"

def main : IO Unit := do
  for n in [:7] do
    for ps in parents n do
      checkTree n (fun i => ⟨(ps[i.val]?.getD 0)%(n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩)
  for n in [:5] do
    for es in streams n do checkEvents es
