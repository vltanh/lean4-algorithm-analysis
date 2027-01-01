module
public import AlgorithmAnalysis.DataStructures.LinkedList
public meta import AlgorithmAnalysis.DataStructures.LinkedList

@[expose] public section
open AlgorithmAnalysis

def main : IO Unit := do
  for n in [:128] do
    let xs := (List.range n).map (fun k => k % 11)
    let slow := LinkedList.byAppend xs
    let fast := LinkedList.reverse xs
    let mid := LinkedList.middle xs
    unless slow.value == xs.reverse && fast.value == slow.value && fast.cost == n &&
        slow.cost == (n+1)*n/2 && mid.value == xs[n/2]? && mid.cost == 3*(n/2) do
      throw (IO.userError s!"reversal or middle at {n}")
    for k in [:n+3] do
      let ans := LinkedList.fromEnd xs k
      unless ans.value == xs.reverse[k]? && ans.cost == n + (n-(k+1)) do
        throw (IO.userError s!"trailing offset {k} of {n}")
