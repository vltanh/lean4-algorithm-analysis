module
public import AlgorithmAnalysis.Sequences.Increasing
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.Sequences.Increasing
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis

def main : IO Unit := do
  for k in [:8] do
    for code in [:3^k] do
      let xs := (List.range k).map fun i => code / 3^i % 3
      let out := Increasing.recover xs
      let expected := xs.sublists.filter (fun l => decide (l.Pairwise (· < ·)))
      let best := (expected.map List.length).max?
      unless expected.contains out.value && some out.value.length == best &&
          out.cost == (Subsequence.lis xs).cost do
        throw (IO.userError s!"increasing subsequence {xs}")
  for xs in [List.range 1000, (List.range 1000).reverse, List.replicate 1000 5] do
    let out := Increasing.recover xs
    unless out.value.isSublist xs && out.value.length == (Subsequence.lis xs).value do
      throw (IO.userError "long monotone input")
