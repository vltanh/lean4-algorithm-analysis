module
public import AlgorithmAnalysis.Sequences.Distribution
public import AlgorithmAnalysis.Sequences.Flag
public import AlgorithmAnalysis.Sequences.ShellSort
public meta import AlgorithmAnalysis.Sequences.Distribution
public meta import AlgorithmAnalysis.Sequences.Flag
public meta import AlgorithmAnalysis.Sequences.ShellSort

@[expose] public section
open AlgorithmAnalysis

def check (xs : List (Fin 4)) : IO Unit := do
  let n := xs.length
  let sorted := xs.mergeSort
  let shell := ShellSort.sort xs
  let custom := ShellSort.sortWith [7,3,0] xs
  let quick := Flag.quickSort xs
  let counting := Distribution.countingSort xs
  let halve := fun i : Fin 4 => (⟨i.val / 2, by omega⟩ : Fin 2)
  let bucket := Distribution.bucketSort halve xs
  let bill := ((List.finRange 2).map fun i =>
    Ordering.pairs (xs.filter (fun x => halve x == i)).length).sum
  unless shell.value == sorted && shell.cost ≤ 2 * Ordering.pairs n &&
      custom.value == sorted && quick.value == sorted && quick.cost ≤ Ordering.pairs n &&
      counting.value == sorted && counting.cost == 2 * (n+4) &&
      bucket.value == sorted && bucket.cost ≤ n+2+bill do
    throw (IO.userError s!"sort {xs}")
  for p in List.finRange 4 do
    let z := Flag.partition p xs.toArray
    let t := z.value
    unless z.cost == n && t.data.toList.mergeSort == sorted && t.lo ≤ t.hi && t.hi ≤ n &&
        t.less.all (· < p) && t.equal.all (· == p) && t.more.all (p < ·) do
      throw (IO.userError s!"three-way partition {xs} {p}")
  for h in [:n+2] do
    let step := ShellSort.pass h xs
    let arr := step.value.toArray
    unless step.value.mergeSort == sorted && step.cost * (h+1) ≤ Ordering.pairs n do
      throw (IO.userError s!"gap {h} {xs}")
    for j in [:n-(h+1)] do
      unless arr[j]! ≤ arr[j+h+1]! do throw (IO.userError s!"lane {h} {xs} {j}")

def main : IO Unit := do
  for n in [:7] do
    for code in [:4^n] do
      check ((List.range n).map fun i => ⟨(code / 4^i) % 4, by omega⟩)
  for n in [8,19,31,44,63] do
    check ((List.range n).map fun i => ⟨(i * i + i / 5 + n) % 4, by omega⟩)
    unless (Flag.quickSort (List.replicate n 4)).cost == n-1 do
      throw (IO.userError s!"equal keys {n}")
