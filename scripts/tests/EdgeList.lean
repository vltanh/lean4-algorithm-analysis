module
public import AlgorithmAnalysis.Graphs.Rules.EdgeList
public meta import AlgorithmAnalysis.Graphs.Rules.EdgeList

@[expose] public section
open AlgorithmAnalysis.EdgeList

def check (es : Edges 3) (qs : List (Fin 3 × Fin 3)) : IO Unit := do
  let reach (p : Fin 3 × Fin 3) :=
    p.1 == p.2 || es.contains p ||
      es.any fun e => p.1 == e.1 && es.contains (e.2,p.2)
  let pops (s : Fin 3) :=
    1 + (es.filter fun e => reach (s,e.1)).length
  let z := batch es qs
  unless z.value == qs.map reach && z.cost .insert == es.length &&
      z.cost .pop == (qs.map fun q => pops q.1).sum do
    throw (IO.userError s!"Batch {es} and {qs}")
  for x in List.finRange 3 do
    unless rows es x == (es.filter fun e => e.1 == x).map Prod.snd do
      throw (IO.userError s!"Wrong row order at {x} for {es}")
  for (x,y) in qs do
    let a := reachable es x y
    unless a.value == reach (x,y) && a.cost == pops x do
      throw (IO.userError s!"Wrong reachability or pop count {es} at {x} to {y}")

def main : IO Unit := do
  let vs := List.finRange 3
  let qs := vs.flatMap fun x => vs.map fun y => (x,y)
  for mask in [:2^qs.length] do
    let es := qs.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    check es qs
    check (es ++ es.reverse) (qs.reverse ++ qs.take 2)
    check es []
  let empty := batch ([] : Edges 0) []
  unless empty.value == [] && empty.cost .insert == 0 && empty.cost .pop == 0 do
    throw (IO.userError "Empty graph")
  IO.println "Edge list construction, reachability and batch costs passed"
