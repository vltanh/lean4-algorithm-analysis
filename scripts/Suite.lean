module
public import AlgorithmAnalysis
public meta import AlgorithmAnalysis

@[expose] public section
/-! Differential tests of candidate generators, checkers and total algorithms. -/
open AlgorithmAnalysis

def ensure (test : Bool) (where_ : String) : IO Unit := do
  if !test then throw (IO.userError where_)

def rnd (seed i j : ℕ) : ℕ :=
  let x := (seed+233)*(i+943) + (j+3)*(i+37) + seed*seed*71
  (x*x*48271+137*x+973) % 2147483647

def testSimple (n mask : ℕ) : IO Unit := do
  let g : Matching.Graph n := fun x y =>
    let i := min x.val y.val
    let j := max x.val y.val
    x != y && mask.testBit (j*(j-1)/2+i)
  let vs := List.finRange n
  let a := Matching.adj g
  let at_ := s!"n={n} mask={mask}"
  let b := Matching.blossom g
  ensure (decide (Matching.Tight g b)) s!"blossom {at_}"
  let (m, cover) := Matching.greedy g
  ensure ((@decide (Matching.Valid g m) (by unfold Matching.Valid; infer_instance)) && cover == Matching.endpoints m &&
    2 * m.card == cover.card && vs.all fun i => vs.all fun j =>
    !g i j || decide (i ∈ cover) || decide (j ∈ cover)) s!"matching and cover {at_}"
  let colors := Coloring.firstFit g
  let independent := Coloring.independent g
  ensure (vs.all fun i =>
    colors i ≤ (a i).length && (a i).all (fun j => colors i != colors j) &&
      (decide (i ∈ independent) || (a i).any (fun y => decide (y ∈ independent)))) s!"color and dominate {at_}"
  let side := fun x : Fin n => decide (x.val < n/2)
  let h := fun x y => g x y && side x != side y
  ensure (decide (Matching.Tight h (Matching.hopcroftKarp h side))) s!"HK {at_}"
  let p := Search.bipartite a
  ensure p.isSome s!"bipartite {at_}"
  let paint := Search.paint a
  ensure (decide (Search.Proper a paint) == decide (∀ i, ¬ Search.doubled a i)) s!"parity {at_}"
  let r := Search.reach a
  let c := Search.components a
  ensure (vs.all fun x => vs.all fun y => (c x == c y) == r x y) s!"CC {at_}"
  let es := vs.flatMap fun x => ((a x).filter (x < ·)).map fun y => (x,y)
  let w : Forest.Graph n es.length := ⟨fun i => (es.get i).1,fun i => (es.get i).2,
    fun i => (rnd mask i.val n % 7 : ℕ) - (3:ℤ)⟩
  let f := Forest.boruvka w
  ensure (decide (Forest.Spanning w f) && Forest.total w id f == Forest.total w id (Forest.kruskal w))
    s!"Boruvka {at_}"
  let actual := Lowlink.lowlink w
  ensure (decide (Lowlink.agree actual (Lowlink.reference w))) s!"lowlink {at_}"

open AlgorithmAnalysis.Search AlgorithmAnalysis.Bucket in
def testDirected (n mask : ℕ) : IO Unit := do
  let a : Row n := fun x =>
    (List.finRange n).flatMap fun y => if mask.testBit (n*x.val+y.val) then [y,y] else []
  let vs := List.finRange n
  let r := Search.strong a
  let rank := Search.number a
  ensure (vs.all fun x => vs.all fun y =>
    ((rank x == rank y) == r x y) && (!Search.reach a x y || rank x ≤ rank y)) s!"rank {n} {mask}"
  ensure (decide (Search.Topo a (Search.sorted a)) != Search.cycle a) s!"rank order {n} {mask}"
  let k := Search.kosaraju a
  let t := Search.tarjan a
  ensure (vs.all fun x => vs.all fun y => (k x == k y) == r x y && (t x == t y) == r x y)
    s!"scc {n} {mask}"
  ensure ((Search.order a).isSome != Search.cycle a) s!"topological {n} {mask}"
  let s := kahn a
  unless decide (Topo a s.1) == !(cycle a) do throw (IO.userError s!"kahn {n} {mask}")
  unless (kahn a).2.isEmpty == !(cycle a) do throw (IO.userError s!"kahn rejected {n} {mask}")
  for u in List.finRange n do
    let expected := (List.finRange n).any fun x => (a x).any fun y => (reach a y x) && (reach a x u)
    unless (s.2.contains u) == expected do throw (IO.userError s!"kahn blocked {n} {mask}")
    for v in List.finRange n do
      unless (decide (distance a u v ≠ ⊤)) == reach a u v do throw (IO.userError s!"distance {n} {mask}")
      unless cycle a || (reach a u v == reach (reduction a) u v) do throw (IO.userError s!"reduction {n} {mask}")
    for k in [:n+2] do
      let possible := (List.finRange n).sublists.any fun t =>
        t.contains u && t.all fun w => k ≤ (t.filter fun z => z ≠ w && (a w).contains z).length
      unless possible == decide (k ≤ coreNumber a u) do throw (IO.userError s!"core {n} {mask}")
  let g : Net n := ⟨a, fun _ => []⟩
  let maxed := decide (allPops g = n * (1 + arcs g))
  unless maxed == (mask == 0 || decide (diameter a ≠ ⊤)) do throw (IO.userError s!"bound {n} {mask}")

def testWeighted (n seed : ℕ) : IO Unit := do
  let vs := List.finRange n
  let cost := fun (x y : Fin n) => (rnd seed x.val y.val % 17 : ℕ) - (8:ℤ)
  ensure (Assignment.solve cost).isSome s!"Hungarian {n} {seed}"
  let g : Closure.Input n := fun i j =>
    if rnd seed i.val j.val % 3 = 0 then none
    else if seed%2 = 0 then some (cost i j) else
      some ((cost i j).natAbs + cost i i - cost j j)
  let a := Closure.read (Closure.table g)
  let v := Vector.replicate n (Vector.replicate n (Closure.Cost.val (-73)))
  let u := Vector.replicate n (Vector.replicate n Closure.Cost.neg)
  let ram := MatrixRAM.program g (Vector.replicate 4 Closure.Cost.neg) v u
  ensure (ram.2 == MatrixRAM.time n && vs.all (fun x => vs.all (fun y => ram.1[x][y] == a x y)))
    s!"matrix machine {n} {seed}"
  let j := Closure.read (Closure.johnsonTable g)
  let dag := fun x y => if x < y then g x y else none
  ensure (Closure.feasible g (Closure.potential g) == vs.all (fun x => a x x != .neg))
    s!"feasible potentials {n} {seed}"
  let d := Closure.read (Closure.table dag)
  let neg := Closure.read (Closure.table (Closure.negateWeights dag))
  let b : Closure.Input n := fun x y => (g x y).map (· % 2)
  let z := Closure.read (Closure.table b)
  let rows := fun (w : ℤ) => cache fun x => vs.filter fun y => b x y == some w
  for s in vs do
    let q := Closure.bellmanFord g s
    let p := Closure.dag dag s
    let measured := Bounds.signed g s
    let priced := Bounds.pricedSigned Unit 2 3 g s
    let affected := vs.filter fun y => a s y == .neg
    let scans := (affected.map fun y => (Closure.arcs g y).length).sum
    let changed := (Closure.Scan.changed g s).length
    ensure (priced.cost == 2 * (n * Bounds.arcCount g) + 3 * (changed + scans))
      s!"priced search {n} {seed}"
    let one := Bounds.pass dag (Closure.Scan.initial s) (Search.sorted (Closure.arcs dag))
    let longest := Closure.dagLongest dag s
    let shortest := Closure.dagShortest dag s
    ensure (measured.cost == n * Bounds.arcCount g && one.cost == Bounds.arcCount dag &&
      vs.all fun y => measured.value y == a s y && (Total.bellmanFord g s).val y == a s y &&
        shortest y == d s y && one.value[y] == d s y &&
        (longest y).elim .inf (fun z => Closure.Cost.val (-z)) == neg s y) s!"passes {n} {seed}"
    let u := (Bucket.run ⟨rows 0,rows 1⟩ [s]).1
    ensure (vs.all fun y => q y == a s y) s!"Bellman-Ford {n} {seed}"
    ensure (vs.all fun y => j s y == a s y) s!"Johnson {n} {seed}"
    ensure (vs.all fun y => p y == d s y) s!"DAG {n} {seed}"
    ensure (Closure.passes dag p s) s!"tight {n} {seed}"
    ensure (vs.all fun y => (u[y].elim .inf (fun w => Closure.Cost.val w)) == z s y)
      s!"0-1 BFS {n} {seed}"

def testFlow (n seed : ℕ) : IO Unit := do
  let vs := List.finRange n
  let some s := vs.head? | return
  let some t := vs.getLast? | return
  if s == t then return
  let c : Flow.Mat n := fun i j =>
    let w := rnd seed i.val j.val
    if w % 3 = 0 then 0 else w%11
  for (name,alg) in [("EK",@Flow.edmondsKarp n),("Dinic",@Flow.dinic n),("PR",@Flow.pushRelabel n)] do
    let r := alg c s t
    ensure (Flow.check c s t r) s!"{name} {n} {seed}"
  let (r,count) := Flow.shortestFlow c s t
  ensure (Flow.check c s t r && count ≤ min (Flow.budget c s t) (Flow.cut c r.side).toNat)
    s!"proved shortest augmentation {n} {seed}"
  let u : Flow.Mat n := fun i j => c (min i j) (max i j)
  let a := Flow.gomoryHu u s
  let links := Flow.compress u a
  for x in vs do
    for y in vs do
      if x != y then
        ensure (Flow.certified u a links x y).isSome s!"GH {n} {seed} {x} {y}"

def accepts {α : Type} {P : α → Prop} : Total.Decision P → Bool
  | .yes _ _ => true
  | .no _ => false

def clauseChecks : IO Unit := do
  let vs := List.finRange 4
  let pairs := vs.flatMap fun i => (vs.filter (i ≤ ·)).map (i,·)
  for k in [:1024] do
    let f : Search.Formula 2 := (pairs.zipIdx.filter (fun ij => k.testBit ij.2)).map Prod.fst
    let sat := (List.range 4).any fun mask =>
      let p := fun x : Fin 2 => mask.testBit x.val
      f.all fun (i,j) => Search.bit p i || Search.bit p j
    ensure (accepts (Total.clauses f) == sat) s!"clause formula {k}"
  for k in [:16] do
    let b := fun i : Fin 2 => (List.finRange 2).filter fun j => k.testBit (2*i.val+j.val)
    for r in [:4] do
      let inv := fun i : Fin 2 => if r.testBit i.val then (1 : Fin 2) else 0
      let valid := (List.range 4).any fun mask => decide (Search.Model b inv (fun x => mask.testBit x.val))
      ensure (accepts (Total.sat b inv) == valid && accepts (Total.clauses (Search.encode b inv)) == valid)
        s!"general complement {k} {r}"

def applications : IO Unit := do
  clauseChecks
  -- These deliberately bad certificates must fail, then the reference
  -- branch independently solves the instance.
  let k3 : Matching.Graph 3 := fun i j => i != j
  let fake : Matching.Result 3 := ⟨∅,∅,[]⟩
  ensure (!(decide (Matching.Tight k3 fake)) &&
    (Total.matching k3 fake).val.card == 1) "malformed matching"
  let cap : Flow.Mat 2 := fun _ _ => 7
  let bogus : Flow.Result 2 := ⟨fun _ _ => 0, fun _ => true⟩
  let ok := Flow.maxFlow (fun _ _ _ => bogus) cap 0 1 (fun _ _ => by change (0:ℤ) ≤ 7; decide) (by decide)
  ensure (!Flow.check cap 0 1 bogus && Flow.div ok.val.f 0 == 7) "malformed flow"
  let z : Closure.Input 4 := fun i j =>
    if i == 0 && j == 1 then some 4 else if i == 1 && j == 1 then some (-1)
    else if i == 1 && j == 2 then some 0 else none
  let p := Closure.certify z (fun _ => .val 0) 0
  ensure (p.val 0 == .val 0 && p.val 1 == .neg && p.val 2 == .neg && p.val 3 == .inf)
    "negative cycle has local effect"
  let b : Closure.Input 3 := fun x y =>
    if x == 0 && y == 1 then some (-3) else if x == 1 && y == 2 then some (-2)
    else if x == 0 && y == 2 then some (-4) else none
  ensure (Bottleneck.widest b 0 2 == .bound (-3) && Bottleneck.minimax b 0 2 == .bound (-4) &&
    Bottleneck.widest b 1 1 == .emptyWalk && Bottleneck.minimax b 2 0 == .unreachable)
    "bottleneck thresholds"
  let a : Bucket.Row 2 := fun _ => [0,1,1]
  let d := (Bucket.bfs a [0,0]).1
  ensure (d[0] == some 0 && d[1] == some 1) "stale and duplicate entries"
  let g : Forest.Graph 3 6 := ⟨[0,1,0,1,2,2].get,[1,0,1,2,2,0].get,fun _ => 0⟩
  ensure (Search.trail g 0).isSome "Euler"
  let a : Forest.Graph 4 5 := ⟨[0,1,2,2,3].get,[1,2,0,3,2].get,fun _ => 1⟩
  ensure (decide (Lowlink.agree (Lowlink.lowlink a) (Lowlink.reference a))) "parallel"
  let neg : Fin 4 → Fin 4 := [1,0,3,2].get
  let vs := List.finRange 4
  for k in [:256] do
    let e := fun (x y : Fin 4) => k.testBit (x.val*2+y.val%2)
    let b := cache fun x => vs.filter fun y => e x y || e (neg y) (neg x)
    ensure (Search.twoSAT b neg).isSome s!"2sat {k}"
    let direct := Search.valuation b neg
    let valid := decide (Search.Model b neg direct)
    ensure (decide (Search.paired b neg) && valid == decide (∀ i, ¬ Search.strong b i (neg i)))
      s!"rank 2sat {k}"
    ensure (valid == (List.range 16).any fun mask =>
      decide (Search.Model b neg (fun x => mask.testBit x.val))) s!"2sat brute force {k}"

def main (args : List String) : IO Unit := do
  match args with
  | ["applications"] =>
    applications
    for n in [:4] do
      for mask in [:2^(n*n)] do testDirected n mask
    IO.println "Applications, parallel edges and directed graphs with loops through n=3 passed"
  | ["simple",part] =>
    let some k := part.toNat? | throw (IO.userError "Expected shard 0 to 3")
    for n in [:6] do
      for mask in [:2^(n*(n-1)/2)] do
        if mask%4 = k then testSimple n mask
    IO.println s!"Simple graphs through n=5, shard {k} passed"
  | ["weighted"] =>
    for seed in [:150] do testWeighted (seed%9) seed
    IO.println "150 signed, DAG, assignment and binary-length cases passed"
  | ["flow"] =>
    for seed in [:100] do testFlow (2+seed%5) seed
    IO.println "100 directed flow networks and 100 all-pairs cut trees passed"
  | _ => throw (IO.userError "Expected applications, simple <shard>, weighted or flow")
