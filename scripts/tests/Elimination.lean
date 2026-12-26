module
public import AlgorithmAnalysis.Graphs.Traversal.Elimination
public meta import AlgorithmAnalysis.Graphs.Traversal.Elimination
public import AlgorithmAnalysis.Graphs.Traversal.Metrics
public meta import AlgorithmAnalysis.Graphs.Traversal.Metrics
public import AlgorithmAnalysis.Graphs.Paths.Relaxation
public meta import AlgorithmAnalysis.Graphs.Paths.Relaxation

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Search

/-- Count source probes from the emitted sequence and the unsuccessful final pass. -/
def probes {n : ℕ} (out : List (Fin n)) : ℕ := Id.run do
  let mut pending := List.finRange n
  let mut total := 0
  for v in out do
    total := total + pending.idxOf v + 1
    pending := pending.erase v
  return total + pending.length

def degreeTests {n : ℕ} (a : Bucket.Row n) (k : ℕ) : ℕ := Id.run do
  let mut pending := List.finRange n
  let mut total := 0
  for _ in [:n] do
    total := total + pending.length
    let next := pending.filter fun x =>
      k ≤ (pending.filter fun y => y != x && (a x).contains y).length
    if next == pending then break
    pending := next
  return total

/-- Expand whole BFS levels at once. A final level may contain only stale copies. -/
def queueEvents {n : ℕ} (a : Bucket.Row n) (s : Fin n) : ℕ := Id.run do
  let mut seen := [s]
  let mut fresh := [s]
  let mut cost := 1
  for _ in [:n] do
    let requests := fresh.flatMap a
    if requests.isEmpty then break
    cost := cost + requests.length + 1
    fresh := (requests.filter fun v => !seen.contains v).eraseDups
    seen := fresh ++ seen
  return cost

def checkRows (n mask : ℕ) : IO Unit := do
  let vs := List.finRange n
  let edge := fun (x y : Fin n) => mask.testBit (n*x.val + y.val)
  let a : Bucket.Row n := fun x => vs.flatMap fun y => if edge x y then [y,y] else []
  let ctx := s!"n={n} mask={mask}"
  let mArcs := (vs.map fun v => (a v).length).sum
  let loops := measuredCycle a
  unless loops.value == cycle a && loops.cost ≤ mArcs * (1 + mArcs) do
    throw (IO.userError s!"return path searches {ctx}")
  let order := Kahn.measured a
  unless order.value == kahn a && order.cost == probes order.value.1 &&
      order.cost ≤ n*(n+1)/2 do
    throw (IO.userError s!"source probes {ctx}")
  let cores := Core.numbers a
  let tests := ((List.range (n+1)).map (degreeTests a)).sum
  unless cores.cost == tests && tests ≤ (n+1)*(n*(n+1)/2) &&
      vs.all (fun v => cores.value v == coreNumber a v) do
    throw (IO.userError s!"core layers {ctx}")
  let m := metrics a
  unless m.value == (radius a, diameter a, center a) &&
      m.cost == (vs.map (queueEvents a)).sum do
    throw (IO.userError s!"metrics {ctx}")
  let g : Closure.Input n := fun u v =>
    if edge u v && u < v then some ((u.val : ℤ) - v.val) else none
  for s in vs do
    let r := Bounds.longestPass g vs s
    unless r.cost == Bounds.arcCount g &&
        vs.all (fun x => r.value x == Closure.dagLongest g s x) do
      throw (IO.userError s!"longest pass {ctx} source={s}")

def main : IO Unit := do
  for n in [:4] do
    for mask in [:2^(n*n)] do checkRows n mask
  for n in [:25] do
    unless (Kahn.measured (Kahn.descending n)).cost == n*(n+1)/2 do
      throw (IO.userError s!"worst source search n={n}")
