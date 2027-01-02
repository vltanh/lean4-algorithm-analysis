module
public import AlgorithmAnalysis.Sequences.PileBounds
public import AlgorithmAnalysis.DynamicProgramming.Machines
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.Sequences.PileBounds
public meta import AlgorithmAnalysis.DynamicProgramming.Machines
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis

def checkPiles (xs : List ℕ) : IO Unit := do
  let z := Towers.solve xs
  let rows := z.value.1
  let path := z.value.2
  let opt := xs.sublists.foldl (fun n ys =>
    if ys.Pairwise (· ≤ ·) then max n ys.length else n) 0
  unless rows.length == opt && path.length == opt && rows.flatten.Perm xs.zipIdx &&
      path.Sublist xs.zipIdx && path.Pairwise (fun p q => p.1 ≤ q.1) do
    throw (IO.userError s!"pile cover {xs} {z.value}")
  unless Subsequence.bound opt + (xs.length-opt) ≤ z.cost &&
      z.cost ≤ Subsequence.bound opt + (xs.length-opt)*Nat.clog 2 (opt+1) do
    throw (IO.userError s!"pile comparisons {xs}")
  for r in rows do
    unless r.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) do
      throw (IO.userError s!"pile order {r}")

abbrev Job := ℕ × ℕ

def fits (k : ℕ) (ys : List Job) : Bool :=
  ys.all fun x => ys.countP (fun y => y.1 ≤ x.1 && x.1 < y.2) ≤ k

def contained (xs : List Job) : List Job → Bool
  | [] => true
  | x::ys => xs.contains x && contained (xs.erase x) ys

def checkSchedule (xs : List Job) (k : ℕ) : IO Unit := do
  let z := Machines.solve Prod.fst Prod.snd k xs
  let n := xs.length
  let used := z.value.flatten
  let opt := xs.sublists.foldl (fun m ys =>
    if fits k ys then max m ys.length else m) 0
  unless z.value.length ≤ k && contained xs used && used.length == opt do
    throw (IO.userError s!"choice {xs} {k} {z.value} {opt}")
  for room in z.value do
    unless room.Pairwise (fun x y => x.2 ≤ y.1) do
      throw (IO.userError s!"overlap {xs} {k} {room}")
  unless z.cost .compare ≤ Frequency.sortBudget n + n*Nat.clog 2 (n+1) &&
      z.cost .cell ≤ n*(4*Fenwick.bits (n+1)) &&
      z.cost .addition + RankCarry.pop (n+1) == n+1 &&
      z.cost .link == used.length do
    throw (IO.userError s!"schedule cost {xs} {k}")

def main : IO Unit := do
  for n in [:8] do
    for xs in (List.replicate n (List.range 3)).sections do checkPiles xs
  for k in [:17] do
    for m in [:9] do
      let high := Towers.solve (List.replicate k 0 ++ Towers.descent 0 m)
      let low := Towers.solve (Towers.descent 0 m ++ List.replicate k 0)
      unless high.cost == Subsequence.bound (k+1) + m*Nat.clog 2 (k+2) &&
          low.cost == Subsequence.bound (k+1) + m do
        throw (IO.userError s!"extreme pile cost {k} {m}")
  let choices := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  for n in [:5] do
    for xs in (List.replicate n choices).sections do
      for k in [:4] do checkSchedule xs k
  for seed in [:55] do
    let xs := (List.range 8).map fun j =>
      let t := ((seed+j)*(3*j+7))%11
      (1000000007+t,1000000008+t+(seed*j)%5)
    for k in [:5] do checkSchedule xs k
