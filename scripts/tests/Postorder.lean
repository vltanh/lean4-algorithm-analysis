module
public import AlgorithmAnalysis.Graphs.Traversal.Postorder
public meta import AlgorithmAnalysis.Graphs.Traversal.Postorder
public import Mathlib.Data.List.Permutation

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def testPostorder {n : ℕ} (a : Bucket.Row n) (rs : List (List (Fin n))) (at_ : String) :
    IO Unit := do
  let vs := List.finRange n
  let reach := Search.closure a
  let arcs := (vs.map fun i => (a i).length).sum
  let pairs := (vs.map fun i => (a i).dedup.length).sum
  for roots in rs do
    let f := Postorder.forest a roots
    let (post, tags) := Search.finish a roots
    ensure (f.cost == 2 * n + arcs && f.value.order == post &&
      vs.all fun v => f.value.tag v == roots.find? (fun u => reach u v) &&
        (f.value.tag v).map Fin.val == some (tags v)) s!"DFS root and postorder {at_}"
  let order := Postorder.order a
  ensure (decide (Search.Topo a order) != Search.cycle a) s!"postorder topological {at_}"
  let z := Postorder.kosaraju a
  let k := Search.kosaraju a
  ensure (z.cost == 4 * n + arcs + pairs && vs.all fun u =>
    (z.value u).map Fin.val == some (k u) && vs.all fun v =>
      ((z.value u == z.value v) == (reach u v && reach v u))) s!"Kosaraju {at_}"
  let undir := cache fun i => a i ++ (vs.filter fun j => (a j).contains i)
  let c := (Postorder.forest undir vs).value.tag
  let undirectedReach := Search.closure undir
  ensure (vs.all fun u => vs.all fun v => (c u == c v) == undirectedReach u v)
    s!"undirected postorder components {at_}"

def main : IO Unit := do
  for n in [:4] do
    let vs := List.finRange n
    for mask in [:2^(n*n)] do
      let a : Bucket.Row n := fun x =>
        vs.flatMap fun y => if mask.testBit (n*x.val+y.val) then [y,y] else []
      testPostorder a vs.permutations s!"n={n} mask={mask}"
  let g : Bucket.Row 7 := fun v =>
    match v.val with
    | 0 => [1, 2, 1]
    | 1 => [1, 0, 3]
    | 2 => [1, 4]
    | 3 => [4, 4]
    | 4 => [5, 5]
    | 5 => [3]
    | _ => []
  testPostorder g [List.finRange 7, (List.finRange 7).reverse, [4, 0, 3, 5, 1, 6, 2]] "nested"
