module
public import AlgorithmAnalysis.Graphs.Traversal.BronKerbosch
public import AlgorithmAnalysis.Advanced.DeBruijn
public meta import AlgorithmAnalysis.Graphs.Traversal.BronKerbosch
public meta import AlgorithmAnalysis.Advanced.DeBruijn

@[expose] public section
open AlgorithmAnalysis

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ys := subsets xs; ys ++ ys.map (x::·)

def checkCliques (n : ℕ) : IO Unit := do
  let vs := List.finRange n
  let pairs := vs.flatMap fun x => (vs.filter (x < ·)).map (x,·)
  for es in subsets pairs do
    let g := fun x y => decide ((x,y) ∈ es || (y,x) ∈ es)
    let d := ((vs.map (fun x => (vs.filter (g x)).length)).max?).getD 0
    let r := BronKerbosch.solve g
    let complete := (subsets vs).filter fun c => c.all fun x => c.all fun y => x==y || g x y
    let maximal := complete.filter fun c =>
      !complete.any (fun e => c.length < e.length && c.all (· ∈ e))
    let cliques := r.value.map fun s => vs.filter (· ∈ s)
    unless cliques.length == maximal.length && maximal.all (· ∈ cliques) &&
        r.cost ≤ BronKerbosch.budget n d n do
      throw <| IO.userError s!"maximal cliques {es} {cliques} {maximal}"

def words (a : ℕ) : ℕ → List (List (Fin a))
  | 0 => [[]]
  | n+1 => (words a n).flatMap fun xs => (List.finRange a).map (·::xs)

def checkWords {a : ℕ} (z : Fin a) (n : ℕ) : IO Unit := do
  let r := DeBruijn.solve n z
  let slices := (List.range (a^(n+1))).map fun i =>
    (List.range (n+1)).map fun j => r.value[i+j]?.getD z
  unless r.value.length == a^(n+1)+n && r.cost == 2*a^(n+1)+1 &&
      (words a (n+1)).all (fun w => slices.count w == 1) do
    throw <| IO.userError s!"word windows {a} {n} {z} {r.value}"

def main : IO Unit := do
  for n in [:5] do checkCliques n
  for n in [:5] do checkWords (0 : Fin 2) n
  for n in [:3] do
    for z in List.finRange 3 do checkWords z n
    checkWords (0 : Fin 1) n
