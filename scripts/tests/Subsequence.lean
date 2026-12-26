module
public import AlgorithmAnalysis.Sequences.Subsequence
public meta import AlgorithmAnalysis.Sequences.Subsequence
public import Mathlib.Data.List.Defs
public meta import Mathlib.Data.List.Defs

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def testSubsequence (xs : List ℕ) : IO Unit := do
  let good := xs.sublists.filter fun ys => (ys.zip ys.tail).all fun (a,b) => a < b
  let k := good.foldl (fun n ys => max n ys.length) 0
  let entries := (List.range k).map fun i =>
    ((good.filter (fun p => p.length == i+1)).filterMap List.getLast?).foldl min ((xs.foldl max 0)+1)
  let r := Subsequence.lis xs
  let z := Subsequence.tails xs
  ensure (entries == z.value && z.value.length == r.value && r.value == k && r.cost == z.cost &&
          xs.length-1 ≤ z.cost && z.cost ≤ Subsequence.bound xs.length &&
          z.cost ≤ xs.length * Nat.clog 2 (k+1) &&
          Subsequence.bound k + (xs.length-k) ≤ z.cost &&
          z.cost ≤ Subsequence.bound k + (xs.length-k) * Nat.clog 2 (k+1))
    s!"subsequence {xs}, expected {entries}, got {z.value}, cost {z.cost}"

def subsequenceChecks : IO Unit := do
  for n in [:9] do
    for mask in [:3^n] do
      testSubsequence ((List.range n).map fun i => mask / 3^i % 3)
  for n in [:65] do
    let inc := List.range n
    let z := Subsequence.tails inc
    let probes := (inc.map fun i => Nat.clog 2 (i+1)).sum
    ensure (z.value == inc && z.cost == probes && z.cost == Subsequence.bound n)
      s!"increasing {n}"
    for k in [1:n+1] do
      let strict := List.range k
      let best := Subsequence.tails (List.replicate (n-k) 0 ++ strict)
      let worst := Subsequence.tails (strict ++ List.replicate (n-k) (k-1))
      ensure (best.value == strict && worst.value == strict &&
              best.cost == Subsequence.bound k + (n-k) &&
              worst.cost == Subsequence.bound k + (n-k) * Nat.clog 2 (k+1))
        s!"fixed LIS length {n}, {k}"
    for xs in [inc.reverse, List.replicate n 3, inc.reverse.map (·/3)] do
      let r := Subsequence.lis xs
      ensure (r.value == min 1 n && r.cost == n-1) s!"decreasing {xs}"
  ensure ((Subsequence.tails [3,1,2,2,5,3]).value == [1,2,3] &&
           (Subsequence.lis (List.range 5)).cost == 8) "subsequence examples"

def main : IO Unit := subsequenceChecks
