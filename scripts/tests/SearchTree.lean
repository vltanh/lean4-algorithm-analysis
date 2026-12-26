module
public import AlgorithmAnalysis.DataStructures.SearchTree
public meta import AlgorithmAnalysis.DataStructures.SearchTree

@[expose] public section
open AlgorithmAnalysis.SearchTree

def samples : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (samples k).flatMap fun xs => (List.range 5).map (· :: xs)

def verifyTree (t : Tree Nat) (want : List Nat) : IO Unit := do
  unless values t == want do
    throw <| IO.userError s!"Tree {reprStr t} expected {want}"
  let m := popMin t
  unless m.cost ≤ height t && m.value.1 == want.head? && values m.value.2 == want.tail &&
      height m.value.2 ≤ height t do
    throw <| IO.userError s!"popMin {reprStr t}"
  let b := balance (values t)
  unless values b.value == want && height b.value == Nat.clog 2 (want.length+1) &&
      b.cost == want.length && height b.value ≤ height t do
    throw <| IO.userError s!"balance {reprStr t}"
  let mut spent := 0
  for k in List.range 7 do
    let q := search k t
    let u := search k b.value
    unless q.cost ≤ height t && u.cost ≤ height b.value && q.value == want.contains k &&
        u.value == q.value do
      throw <| IO.userError s!"search {k} in {reprStr t}"
    if q.value then spent := max q.cost spent
    let rem := erase k t
    let add := put k t
    unless rem.cost ≤ height t && values rem.value == want.filter (· != k) &&
        height rem.value ≤ height t do
      throw <| IO.userError s!"erase {k} in {reprStr t}"
    let insertSet := if want.contains k then want else (k::want).mergeSort
    unless add.cost == q.cost && values add.value == insertSet && height add.value ≤ height t + 1 do
      throw <| IO.userError s!"put {k} in {reprStr t}"
  unless spent == height t do
    throw <| IO.userError s!"search maximum {reprStr t}"

def checks : IO Unit := do
  for n in List.range 6 do
    for xs in samples n do
      let set := xs.foldl (fun seen x => if seen.contains x then seen else x::seen) ([] : List Nat)
      let t := xs.foldl (fun tree x => (put x tree).value) Tree.empty
      verifyTree t set.mergeSort
      let b := balance xs
      unless b.cost == n && values b.value == xs && height b.value == Nat.clog 2 (n + 1) do
        throw <| IO.userError s!"balance {xs}"
  for n in List.range 200 do
    let xs := List.range n
    let b := balance xs
    unless b.cost == n && values b.value == xs && height b.value == Nat.clog 2 (n + 1) do
      throw <| IO.userError s!"balance larger {xs}"
  IO.println "Search tree checks passed"

def main : IO Unit := do
  checks
