module
public import AlgorithmAnalysis.Sequences.StringSort
public meta import AlgorithmAnalysis.Sequences.StringSort

@[expose] public section
open AlgorithmAnalysis.StringSort

def keys : Array (Word 2) := #[[], [0], [1], [0,1], [0,0], [1,0,1], [1,0,0]]

def main : IO Unit := do
  for n in [:6] do
    for code in [:keys.size ^ n] do
      let xs := (List.range n).map fun i => (keys[(code / keys.size ^ i) % keys.size]!, i)
      let z := msd Prod.fst xs
      let ref := xs.mergeSort (fun x y => decide (x.1 ≤ y.1))
      unless z.value == ref && z.cost ≤ xs.length + symbols Prod.fst xs do
        throw (IO.userError s!"string sort {xs}")
  for w in keys do
    for n in [2,3,10] do
      unless (msd id (List.replicate n w)).cost == n * (w.length+1) do
        throw (IO.userError s!"uniform {w}, {n}")
  unless (msd id ([[],[],[]] : List (Word 0))).cost == 3 do
    throw (IO.userError "empty alphabet")
  unless (msd id ([[],[0],[1]] : List (Word 2))).cost == 3 do
    throw (IO.userError "singleton buckets")
