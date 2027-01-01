module
public import AlgorithmAnalysis.Sequences.Majority
public meta import AlgorithmAnalysis.Sequences.Majority

@[expose] public section
open AlgorithmAnalysis.Majority

def main : IO Unit := do
  for n in [:10] do
    for code in [:3^n] do
      let xs := (List.range n).map fun i => (code / 3^i) % 3
      let reference := (List.range 3).find? fun x => n < 2 * xs.count x
      let s := vote xs
      let z := solve xs
      unless z.value == reference && s.cost ≤ n-1 && z.cost ≤ 2*n-1 &&
          z.cost == s.cost + (if s.value.isSome then n else 0) do
        throw (IO.userError s!"majority {xs}")
      for x in [:3] do
        unless 2*xs.count x + balance s.value ≤ n + 2*support x s.value do
          throw (IO.userError s!"cancellation {xs}, {x}")
  for n in [:100] do
    unless (solve (List.replicate n true)).cost == 2*n-1 do
      throw (IO.userError s!"comparison maximum {n}")
