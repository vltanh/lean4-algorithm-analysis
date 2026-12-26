module
public import AlgorithmAnalysis.Graphs.Matching.Bipartite
public meta import AlgorithmAnalysis.Graphs.Matching.Bipartite

@[expose] public section
open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

open AlgorithmAnalysis.Bipartite in
def testBoard (n m mask : ℕ) : IO Unit := do
  let g : Board n m := fun i j => mask.testBit (m*i.val+j.val)
  let rows := List.finRange n
  let cols := List.finRange m
  let pairs := rows.flatMap fun i => cols.map fun j => (i,j)
  let edges := pairs.filter fun e => g e.1 e.2
  let (a, c, k) := Bipartite.solve g
  let selected := pairs.filter fun e => a e.1 e.2
  let chosen := (rows.filter c.1).length + (cols.filter c.2).length
  let matching := fun s : List (Fin n × Fin m) =>
    decide (s.map Prod.fst).Nodup && decide (s.map Prod.snd).Nodup
  let context := s!"n={n} m={m} mask={mask}"
  ensure (matching selected && selected.all (fun e => edges.contains e) &&
    selected.length == chosen && k == selected.length &&
    edges.all (fun e => c.1 e.1 || c.2 e.2)) s!"matching and cover {context}"
  ensure (edges.sublists.all fun t => !matching t || t.length ≤ selected.length)
    s!"maximum matching {context}"
  ensure ((List.range (2^(n+m))).all fun t =>
    chosen ≤ ((List.range (n+m)).filter t.testBit).length ||
    edges.any fun e => !t.testBit e.1.val && !t.testBit (n+e.2.val))
    s!"minimum cover {context}"
  let adjacent := fun s : List (Fin n) => cols.filter fun j => s.any (fun i => g i j)
  let x := rows.filter fun i => !c.1 i
  ensure (adjacent x == cols.filter c.2 && x.length + selected.length == n + (adjacent x).length &&
    rows.sublists.all (fun s => s.length - (adjacent s).length ≤ n - selected.length))
    s!"Hall deficiency {context}"
  match Bipartite.hall g with
  | .inl f =>
    ensure (selected.length == n && decide (rows.map f.val).Nodup && rows.all (fun i => g i (f.val i)))
      s!"Hall representatives {context}"
  | .inr s =>
    ensure (selected.length < n && x == rows.filter (fun i => decide (i ∈ s.val)) &&
      (adjacent x).length < x.length) s!"Hall obstruction {context}"

def testBoards : IO Unit := do
  for n in [:4] do
    for m in [:4] do
      for mask in [:2^(n*m)] do testBoard n m mask

def main : IO Unit := testBoards
