module
public import AlgorithmAnalysis.Graphs.Paths.Topological
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.Graphs.Paths.Topological
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis.Topological

def arc (mask i j : Nat) := mask.testBit (j * (j-1) / 2 + i)
def parents (mask : Nat) : Incoming := fun k =>
  (List.finRange k).filter (fun i => arc mask i k)

def walk (mask : Nat) : List Nat → Bool
  | [] | [_] => true
  | i :: j :: xs => arc mask i j && walk mask (j :: xs)

def checkDAG (n mask : Nat) : IO Unit := do
  let g := parents mask
  let d := fun i => (i * 3 + mask) % 7
  let m := ((List.range n).map fun i => (g i).length).sum
  let critical := criticalPath g d n
  let endAt := makespan g d n
  let mut worst := 0
  for j in List.finRange n do
    let chains := ((List.range j.val).sublists.map (· ++ [j.val])).filter (walk mask)
    let time := (chains.map fun xs => (xs.map d).sum).max?.getD 0
    worst := max worst time
    unless critical.value[j.val] == time && critical.cost == n+m do
      throw (IO.userError s!"finish {mask} {n} {j}")
    for s in [:n] do
      let c := count g s n
      let size := (chains.filter (·.head? == some s)).length
      unless c.value[j.val] == size && c.cost == n+m do
        throw (IO.userError s!"paths {mask} {n} {s} {j}")
  unless endAt.value == worst && endAt.cost == n+m+n do
    throw (IO.userError s!"makespan {mask} {n}")

def main : IO Unit := do
  for n in [:6] do
    for mask in [:2 ^ (n * (n-1) / 2)] do checkDAG n mask
  let repeated : Incoming := fun k => (List.finRange k) ++ (List.finRange k)
  unless (count repeated 0 4).value.toList == [1,2,6,18] do
    throw (IO.userError "parallel edges")
