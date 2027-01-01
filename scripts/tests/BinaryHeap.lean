module
public import AlgorithmAnalysis.Sequences.ArrayHeapSort
public meta import AlgorithmAnalysis.Sequences.ArrayHeapSort

@[expose] public section
open AlgorithmAnalysis

def verify (a : Array Nat) (keys : List Nat) : IO Unit := do
  unless a.toList.mergeSort == keys.mergeSort do throw (IO.userError "heap keys")
  for i in [1:a.size] do
    unless a[(i-1)/2]! ≤ a[i]! do throw (IO.userError s!"parent {a} {i}")

def check (xs : List Nat) : IO Unit := do
  let n := xs.length
  let sorted := xs.mergeSort
  let z := BinaryHeap.sort xs
  let build := BinaryHeap.build xs.toArray
  let limit := n - RankCarry.pop n
  unless z.value == sorted && build.cost ≤ limit &&
      z.cost ≤ limit + n * (1 + Nat.log 2 n) do throw (IO.userError s!"sort {xs}")
  verify build.value xs
  let mut q := #[]
  let mut keys := []
  for x in xs do
    let push := BinaryHeap.insert q x
    unless push.cost ≤ Nat.log 2 (q.size+1) do throw (IO.userError "rise")
    q := push.value
    keys := x :: keys
    verify q keys
  let mut rest := sorted
  for x in sorted do
    let pop := BinaryHeap.extract q
    unless pop.value.1 == some x && pop.cost ≤ 1 + Nat.log 2 (q.size-1) do
      throw (IO.userError s!"extract {q}")
    q := pop.value.2
    rest := rest.tail
    verify q rest
  let last := BinaryHeap.extract q
  unless last.value.1 == none && last.cost == 0 && last.value.2.isEmpty do
    throw (IO.userError "empty heap")

def main : IO Unit := do
  for n in [:8] do
    for code in [:3^n] do check ((List.range n).map fun i => (code / 3^i) % 3)
  for n in [9,16,17,31,32,65,127,256] do
    check (List.range n).reverse
    check ((List.range n).map fun i => (i * i + 13 * i) % 97)
