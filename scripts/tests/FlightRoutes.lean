module
public import AlgorithmAnalysis.Advanced.RouteCounts
public import AlgorithmAnalysis.Advanced.LayeredTicket
public meta import AlgorithmAnalysis.Advanced.RouteCounts
public meta import AlgorithmAnalysis.Advanced.LayeredTicket

@[expose] public section
open AlgorithmAnalysis WalkQueue
abbrev V := Fin 3
abbrev Flights := List (Arc V)

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a::as => let rest := subsets as; rest ++ rest.map (a::·)

/- Enumerate concrete walks, recording endpoint, total, best saving
from one ticket and number of edges. The empty route has no saving. -/
abbrev Route := V × ℕ × ℕ × ℕ

def prefixWalks (es : Flights) : ℕ → Route → List Route
  | 0,q => [q]
  | n+1,(v,d,r,h) => (v,d,r,h) :: es.flatMap fun (x,y,w) =>
    if x==v then prefixWalks es n (y,d+w,max r (w-w/2),h+1) else []

def check (es : Flights) (positive : Bool) : IO Unit := do
  let s : V := 0
  let triples := prefixWalks es 5 (s,0,0,0)
  let distances := dijkstra es s
  let summary := RouteCounts.solve es s
  unless distances.cost ≤ bound 1 es.length &&
      (!positive || summary.cost ≤ bound 1 es.length + es.length) do
    throw <| IO.userError s!"route budget {es} {s}"
  for t in List.finRange 3 do
    let trips := triples.filter fun q => q.1 == t
    let ds := trips.map fun q => q.2.1
    unless distances.value t == ds.min? do
      throw <| IO.userError s!"Dijkstra {es} {s} {t}"
    let ticketed := (trips.filterMap fun (_,d,r,h) => if h == 0 then none else some (d-r)).min?
    let f := SparseTicket.offers es s t
    let b := SparseTicket.layered es s t
    unless f.value == SparseTicket.fare ticketed && b.value == f.value &&
        f.cost ≤ 2*bound 1 es.length + es.length && b.cost ≤ bound 1 (3*es.length) do
      throw <| IO.userError s!"discount {es} {s} {t} {repr f.value} {ticketed}"
    if positive then
      let answer := ds.min?.map fun z =>
        (z,RouteCounts.stats (trips.filterMap fun (_,d,_,h) => if d == z then some h else none))
      unless summary.value t == answer do
        throw <| IO.userError s!"route statistics {es} {s} {t} {repr answer}"
      for k in [0,1,2,5] do
        let a := shortest (rows es) s t k
        let expected := ((ds.filter (· ≤ 5)).mergeSort).take k
        unless a.value.filter (· ≤ 5) == expected && a.cost ≤ bound k es.length &&
            a.value == a.value.mergeSort && a.value.length ≤ k do
          throw <| IO.userError s!"k shortest {es} {s} {t} {k} {a.value}"

def main : IO Unit := do
  let arcs : Flights := [(0,1,1),(0,1,1),(1,2,2),(2,0,1),(0,2,3),(1,1,1),(2,2,3)]
  for es in [arcs] ++ subsets (arcs.take 5) do check es true
  let free : Flights := [(0,1,0),(1,1,0),(1,2,1),(2,0,0),(2,1,2),(0,2,7)]
  for es in [free] ++ subsets (free.take 5) do check es false
