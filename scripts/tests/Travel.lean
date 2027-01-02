module
public import AlgorithmAnalysis.Graphs.Traversal.Travel
public meta import AlgorithmAnalysis.Graphs.Traversal.Travel

@[expose] public section
open AlgorithmAnalysis

def rows (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k+1 => (rows n k).flatMap fun xs => (List.finRange n).map (·::xs)

def steps {n : ℕ} (p : Lifting.Row n) : ℕ → Fin n → List (Fin n)
  | 0,x => [x]
  | k+1,x => x::steps p k (p x)

def check (n : ℕ) (p : Lifting.Row n) : IO Unit := do
  let z := Functional.build p
  let vs := List.finRange n
  unless z.cost ≤ (4 * Functional.levels n + 1) * n do
    throw <| IO.userError s!"successor preprocessing {vs.map p}"
  for x in vs do
    let path := steps p (2*n) x
    let cycle := (path.drop n).eraseDups
    let a := z.value.label x
    unless a.period == cycle.length && some a.anchor == cycle.min? &&
        some a.stem == path.findIdx? (fun y => y ∈ cycle) do
      throw <| IO.userError s!"successor metadata {vs.map p} {x} {repr a}"
    for y in vs do
      let q := Functional.query z.value x y
      unless q.value == path.idxOf? y && q.cost == Functional.levels n + 1 do
        throw <| IO.userError s!"successor travel {vs.map p} {x} {y} {q.value}"

def main : IO Unit := do
  for n in [:6] do
    for xs in rows n n do check n (fun i => xs[i.val]?.getD i)
