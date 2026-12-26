module
public import AlgorithmAnalysis.Structures.Leftist
public meta import AlgorithmAnalysis.Structures.Leftist

@[expose] public section
open AlgorithmAnalysis.Leftist.Heap
open AlgorithmAnalysis.Leftist

def words : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun l => [-1,0,1].map fun x => x::l

def checkMin (h : Heap ℤ) : List ℤ → Bool
  | [] => (extractMin h).value.isNone
  | x::xs =>
    let q := extractMin h
    match q.value with
    | none => false
    | some (y,t) =>
      x == y && t.size+1 == h.size && q.cost ≤ 2 * Nat.log 2 (h.size+1) && checkMin t xs

def checks : IO Unit := do
  for d in List.range 10 do
    let a := perfect 0 d
    let b := perfect 1 d
    unless a.rank == Nat.log 2 (a.size+1) && (meld a b).cost == d + d - 1 do
      throw <| IO.userError s!"perfect heaps of rank {d}"
  for n in List.range 7 do
    for xs in words n do
      let target := xs.mergeSort
      let q := sort xs
      unless q.value == target && q.cost ≤ 3 * n * Nat.log 2 (n+1) do
        throw <| IO.userError s!"sort {xs}"
      for i in List.range (n+1) do
        let a := (load (xs.take i)).value
        let b := (load (xs.drop i)).value
        let c := meld a b
        let h := c.value
        unless c.cost ≤ a.rank + b.rank - 1 && h.size == n && h.rightSpine == h.rank &&
            2^h.rank ≤ n+1 && h.keys.mergeSort == target && (drain n h).value == target do
          throw <| IO.userError s!"meld {xs} at {i}"
        unless checkMin h target do
          throw <| IO.userError s!"extractMin {xs} at {i}"
  IO.println "Priority queue checks passed"

def main : IO Unit := do
  checks
