module
public import AlgorithmAnalysis.Graphs.Paths.Heuristic
public meta import AlgorithmAnalysis.Graphs.Paths.Heuristic

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Setting

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def early : IO Unit := do
  let g : Closure.Input 4 := fun x y =>
    match x.val, y.val with
    | 0, 1 => some (-5)
    | 0, 2 => some 4
    | 1, 3 => some 9
    | _, _ => none
  let h : Fin 4 → ℤ := fun x => if x = 0 then -5 else 0
  let z := heuristic g 0 h
  let e := search z (fun x => x == 1)
  let a := search z (fun _ => false)
  let initial := astar g 0 0 h
  ensure (initial.cost == 3 && tagged initial.value == .val 0) "source"
  ensure (e.cost == 7 && tagged (e.value 1) == .val (-5) && tagged (e.value 3) == .inf)
    "stopping before goal row"
  ensure (a.cost == 9 && tagged (a.value 3) == .val 4) "finishing after goal row"

def test (n mask : ℕ) : IO Unit := do
  let xs := List.finRange n
  let h := fun i : Fin n => 3 * (i.val : ℤ) - 2
  let q : Closure.Input n := fun i j =>
    if mask.testBit (i.val*n + j.val) then some ((i.val+j.val+mask)%3 : ℕ) else none
  let g : Closure.Input n := fun i j => (q i j).map (· + h i - h j)
  let p := Closure.potential g
  let m := ((List.range (n*n)).filter mask.testBit).length
  let total := n * (n-1) / 2 + m
  let dg := Closure.read (Closure.table g)
  let dq := Closure.read (Closure.table q)
  let raw : Closure.Input n := fun i j => (g i j).map (· - 3)
  for s in xs do
    let a := search (heuristic g s h) (fun _ => false)
    ensure (a.cost == total) s!"complete {n} {mask} {s}"
    let checked := Bounds.checkRow g (dg s) s
    ensure (checked.value && checked.cost ≤ 1+m) s!"tight arcs {n} {mask} {s}"
    for t in xs do
      let loc := s!"{n} {mask} {s} {t}"
      let length := (xs.filter fun i => (g t i).isSome).length
      let z := astar g s t h
      ensure (decide (z.cost + length ≤ total) && tagged z.value == dg s t &&
        tagged ((a.value t).map (· - h t)) == dg s t) s!"A* {loc}"
      ensure (tagged (astar g s t (fun i => -p i)).value == dg s t) s!"potential {loc}"
      ensure (tagged (astar q s t (fun _ => 0)).value == dq s t) s!"Dijkstra {loc}"
      let b := search (bottleneck raw s) (fun x => x == t)
      let wide := Bottleneck.measuredWidest raw s t
      let narrow := Bottleneck.measuredMinimax raw s t
      ensure (decide (wide.value = Bottleneck.widest raw s t) &&
          decide (narrow.value = Bottleneck.minimax raw s t) &&
          wide.cost ≤ m*(1+m) && narrow.cost ≤ m*(1+m)) s!"threshold work {loc}"
      let expected : WithTop (WithBot ℤ) := match Bottleneck.minimax raw s t with
        | .emptyWalk => ↑(⊥ : WithBot ℤ)
        | .unreachable => ⊤
        | .bound w => ↑(w : WithBot ℤ)
      ensure (decide (b.value t = expected) && decide (b.cost + length ≤ total)) s!"minimax {loc}"
      for i in [:20] do
        let r := (i : ℤ) - 11
        ensure (decide (b.value t ≤ (r : WithBot ℤ)) ==
          Search.reach (Bottleneck.below raw r) s t) s!"threshold {loc} {r}"

def main : IO Unit := do
  early
  for n in [1:4] do
    for mask in [:2^(n*n)] do test n mask
  IO.println "Goal, full and threshold checks passed"
