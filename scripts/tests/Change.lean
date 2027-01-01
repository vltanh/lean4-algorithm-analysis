module
public import AlgorithmAnalysis.DynamicProgramming.Change
public meta import AlgorithmAnalysis.DynamicProgramming.Change

@[expose] public section
open AlgorithmAnalysis

/-- Extend a partial payment while its sum stays in range. -/
def enumerate (stock : List ℕ) (n : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, xs => if xs.sum == n then [xs] else []
  | k+1, xs =>
    if xs.sum == n then [xs] else
      (stock.filter fun d => d > 0 && xs.sum + d ≤ n).flatMap fun d => enumerate stock n k (d :: xs)

def main : IO Unit := do
  for mask in [:64] do
    let cs := (List.range 6).filter mask.testBit
    for n in [:10] do
      let allWays := enumerate cs n n []
      let sorted := (allWays.map fun xs => xs.mergeSort).eraseDups
      let a := Change.ordered cs n
      let b := Change.unordered cs n
      let best := Cutting.change cs n
      unless a.value == allWays.length && a.cost == n * cs.length &&
          b.value == sorted.length && b.cost == (n+1)*cs.length &&
          best.value.isNone == sorted.isEmpty do
        throw (IO.userError s!"payment {cs}, {n}")
  unless (Change.unordered [1,5,10,25,50] 100).value == 292 do
    throw (IO.userError "change for one dollar")
