module
public import AlgorithmAnalysis.Sequences.Ordering
public meta import AlgorithmAnalysis.Sequences.Ordering

@[expose] public section
open AlgorithmAnalysis.Ordering

def checkSort (xs : List ℤ) : IO Unit := do
  let ys := xs.mergeSort
  let n := xs.length
  let bound := n * (n - 1) / 2
  let d := Nat.clog 2 n
  let inv := inversions xs
  let i := insertion xs
  let m := mergeSort xs
  let q := quickSort xs
  let s := selectionSort xs
  let b := bubbleSort xs
  unless [i, m, q, s, b].all (fun z => z.value == ys) &&
      s.cost == bound && b.cost == bound && decide (i.cost ≤ bound) &&
      decide (inv ≤ i.cost) && decide (i.cost ≤ inv + (n - 1)) &&
      decide (q.cost ≤ bound) && decide (m.cost + 2^d ≤ n*d + 1) &&
      (quickSort ys).cost == bound do throw (IO.userError s!"ordering {xs}")

def main : IO Unit := do
  for n in [:7] do
    for code in [:3^n] do
      checkSort ((List.range n).map fun i => ((code / 3^i) % 3 : ℕ) - (1 : ℤ))
  for n in [0, 1, 2, 15, 16, 17, 31, 32, 33] do
    let xs := ((List.range n).map Int.ofNat).reverse
    checkSort xs
    checkSort (List.replicate n (-7))
    unless (insertion xs).cost == n * (n - 1) / 2 do throw (IO.userError "reverse order")
  IO.println "Comparison sorting checks passed"
