module
public import AlgorithmAnalysis.Sequences.Selection
public meta import AlgorithmAnalysis.Sequences.Selection

@[expose] public section
open AlgorithmAnalysis.Ordering

def checkSelection (xs : List ℤ) : IO Unit := do
  let ys := xs.mergeSort
  let n := xs.length
  let worst := n * (n - 1) / 2
  let bounds := extrema xs
  unless bounds.value.map Prod.fst == ys.head? && bounds.value.map Prod.snd == ys.getLast? &&
      bounds.cost == 3 * (n - 1) / 2 && (median xs).value == ys[n/2]? do
    throw (IO.userError s!"Extrema or median on {xs}")
  for k in [:n+2] do
    let z := selectK xs k
    let m := n - 1 - k
    unless z.value == ys[k]? && decide (z.cost ≤ worst) &&
        (selectK ys k).cost + m * (m - 1) / 2 == worst do
      throw (IO.userError s!"Selection at {k} on {xs}")
    for a in [(-2 : ℤ), -1, 0, 1, 2] do
      let lo := xs.countP (· < a)
      let hi := xs.countP (· ≤ a)
      unless (z.value == some a) == decide (lo ≤ k ∧ k < hi) do
        throw (IO.userError s!"Rank at {k} on {xs} for {a}")

def main : IO Unit := do
  for n in [:7] do
    for code in [:3^n] do
      checkSelection ((List.range n).map fun i => ((code / 3^i) % 3 : ℕ) - (1 : ℤ))
  for n in [15,16,17,31,32,33] do
    checkSelection ((List.range n).map Int.ofNat).reverse
    checkSelection (List.replicate n (-3))
  IO.println "Selection, median and paired extrema checks passed"
