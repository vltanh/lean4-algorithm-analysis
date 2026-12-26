module
public import AlgorithmAnalysis.DynamicProgramming.Packing
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.DynamicProgramming.Packing
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis.Packing

def checkPack (xs : List ℕ) (w p : ℕ → ℕ) : IO Unit := do
  let c := total w xs + 1
  let sub := xs.sublists
  let z := table w p c xs
  let rev := table w p c xs.reverse
  unless z.cost == xs.length * (c + 1) && z.cost == rev.cost do
    throw (IO.userError s!"table costs {xs}")
  for j in List.finRange (c + 1) do
    let r := z.value j
    let opt := sub.foldl (fun m a => if total w a ≤ j.val then max m (total p a) else m) 0
    unless sub.contains r.items && decide (total w r.items ≤ j.val) && total p r.items == opt &&
        r.gain == opt && (rev.value j).gain == opt do
      throw (IO.userError s!"optimum {xs} {j}")

def checkPartition (xs : List ℕ) : IO Unit := do
  let sub := xs.sublists
  for c in [:xs.sum + 2] do
    let z := subsetSum c xs
    let valid := z.value.all fun ys => sub.contains ys && ys.sum == c
    unless valid && z.value.isSome == sub.any (fun ys => ys.sum == c) &&
        z.cost == xs.length * (c + 1) do throw (IO.userError s!"subset sum {xs} {c}")
  let z := partition xs
  let z' := balance id xs
  let (a, b) := z'.value
  let k := if xs.sum % 2 == 0 then xs.length * (xs.sum / 2 + 1) else 0
  unless z.cost == k && z.value.isSome == sub.any (fun ys => 2 * ys.sum == xs.sum) &&
      z.value.all (fun ys => sub.contains ys && 2 * ys.sum == xs.sum) &&
      z'.cost == xs.length * (xs.sum / 2 + 1) && sub.contains a && sub.contains b &&
      (a ++ b).mergeSort == xs.mergeSort && decide (a.sum ≤ b.sum) &&
      sub.all (fun ys =>
        let smaller := min ys.sum (xs.sum - ys.sum)
        let larger := max ys.sum (xs.sum - ys.sum)
        decide (b.sum ≤ larger) && decide (b.sum - a.sum ≤ larger - smaller)) do
    throw (IO.userError s!"partition or balance {xs}")

def main : IO Unit := do
  for n in [:6] do
    for mask in [:3^n] do
      checkPartition ((List.range n).map fun i => mask / 3^i % 3)
  for n in [:4] do
    for mask in [:9^n] do
      checkPack ((List.range n).map fun i => mask / 9^i % 9) (· / 3) (· % 3)
  checkPartition [1,1,3,5,9,9,9]
  checkPack [0,0,2,2,3,4,5,6,7,8] (· / 3) (· % 3)
  IO.println "Packing and balancing checks passed"
