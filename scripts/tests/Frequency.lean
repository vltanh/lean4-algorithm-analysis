module
public import AlgorithmAnalysis.Sequences.Frequency
public meta import AlgorithmAnalysis.Sequences.Frequency

@[expose] public section
open AlgorithmAnalysis.Frequency

def check (xs qs : List Nat) : IO Unit := do
  let expected := qs.map fun k => (xs.filter (· == k)).length
  let n := xs.length
  let q := qs.length
  let a := linear xs qs
  let b := indexed xs qs
  let c := adaptive xs qs
  let selected := if q*n ≤ indexBudget n q then a else b
  unless a.value == expected && b.value == expected && c.value == expected &&
      a.cost == q*n && b.cost ≤ indexBudget n q && c.cost == selected.cost &&
      c.cost ≤ min (q*n) (indexBudget n q) do
    throw (IO.userError s!"Frequencies {xs} and {qs}. Expected {expected}. Got {repr a}, {repr b}, {repr c}")

def main : IO Unit := do
  for n in [:7] do
    for seed in [:3^n] do
      let xs := (List.range n).map fun i => seed / 3^i % 3
      for qs in [[], [3], [0,1,2,2,3]] do
        check xs qs
  for n in [7,8,9,15,16,17,31,32,33,63,64,65,128] do
    for q in [0,1,3,5,6,7,8,16,64] do
      for xs in [List.range n, (List.range n).reverse, List.replicate n 1,
          (List.range n).map (· % 9)] do
        check xs ((List.range q).map (· % 11))
  IO.println "Frequency answers, comparison counts and branch selection passed"
