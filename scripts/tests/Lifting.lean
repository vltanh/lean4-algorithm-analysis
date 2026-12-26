module
public import AlgorithmAnalysis.Graphs.Traversal.Lifting
public meta import AlgorithmAnalysis.Graphs.Traversal.Lifting

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def testSuccessors {n : ℕ} (p : Lifting.Row n) (k : ℕ) (at_ : String) : IO Unit := do
  let vs := List.finRange n
  let table := Lifting.build p k
  let ctx := s!"n={n} k={k} {at_}"
  ensure (table.cost == n*k && table.value.length == k &&
    table.value.zipIdx.all fun (g,j) => vs.all fun x => g x == p^[2^j] x)
    s!"lifting rows {ctx}"
  for x in vs do
    for d in [:2*2^k+2] do
      let q := Lifting.jump table.value d x
      ensure (q.cost == k && q.value == p^[d % 2^k] x) s!"jump {ctx} {x} {d}"
    for y in vs do
      let q := Lifting.together table.value x y
      ensure (q.cost == k) s!"joint cost {ctx} {x} {y}"
      for j in [:2^k] do
        let u := p^[j] x
        let v := p^[j] y
        if u != v && p u == p v then
          ensure (q.value == (u,v)) s!"joint predecessor {ctx} {x} {y} {j}"

def testRooted (n seed : ℕ) : IO Unit := do
  let vs := List.finRange (n+1)
  let p : Lifting.Row (n+1) := fun x =>
    if h : x.val = 0 then x else
    let t := seed*117 + x.val*71 + seed*seed + x.val*x.val
    let w := if seed = 0 then x.val - 1 else if seed = 1 then 0 else (t*t*17 + t*19 + 37) / 13
    ⟨w % x.val, (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).trans x.isLt⟩
  let chains := Vector.ofFn fun x : Fin (n+1) => (List.range (n+1)).map fun j => p^[j] x
  let chain := fun x : Fin (n+1) => chains[x]
  let d := fun x => (chain x).idxOf 0
  let k := Nat.clog 2 (n+1)
  let t := Lifting.build p k
  for x in vs do
    for y in vs do
      let q := Lifting.lca p d t.value x y
      let expected := (chain x).find? (chain y).contains
      let direct := (chain x).contains y || (chain y).contains x
      ensure (expected == some q.value && q.cost == if direct then 2*k else 3*k+1)
        s!"ancestor n={n+1} seed={seed} x={x} y={y}"

def liftingChecks : IO Unit := do
  for n in [:5] do
    for mask in [:n^n] do
      let p : Lifting.Row n := fun x =>
        ⟨mask / n^x.val % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩
      for k in [:Nat.clog 2 n + 2] do
        testSuccessors p k s!"mask={mask}"
  for n in [:14] do
    for seed in [:12] do testRooted n seed

def main : IO Unit := liftingChecks
