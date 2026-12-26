module
public import AlgorithmAnalysis.DynamicProgramming.Pascal
public meta import AlgorithmAnalysis.DynamicProgramming.Pascal

@[expose] public section
open AlgorithmAnalysis.Pascal

/-- Count subsets directly by splitting on membership of the last element. -/
def subsets : ℕ → List ℕ
  | 0 => [0]
  | n+1 =>
    let sizes := subsets n
    sizes ++ sizes.map Nat.succ

def main : IO Unit := do
  for n in [:14] do
    let sizes := subsets n
    let full := row n (n+2)
    unless full.cost == n * (n+2) do throw (IO.userError "row charge")
    for k in [:n+3] do
      let a := byRows n k
      let b := single n k
      let expected := sizes.count k
      unless a.value == expected && b.value == expected &&
        a.cost == n * min k (n-k) && b.cost == k * (n-k) &&
        a.cost == b.cost + (min k (n-k))^2 do
        throw (IO.userError s!"coefficient at {n}, {k}")
      if h : k < n+2 then
        unless full.value ⟨k,h⟩ == sizes.count (k+1) do
          throw (IO.userError s!"column at {n}, {k+1}")
  IO.println "Binomial coefficient, row and addition checks passed"
