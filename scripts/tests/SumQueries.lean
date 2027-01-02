module
public import AlgorithmAnalysis.Sequences.FourSum
public import AlgorithmAnalysis.Sequences.MergedSums
public import AlgorithmAnalysis.Sequences.PrefixCounts
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.Sequences.FourSum
public meta import AlgorithmAnalysis.Sequences.MergedSums
public meta import AlgorithmAnalysis.Sequences.PrefixCounts
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis

def intervalCount (xs : List ℤ) (g : ℤ) : ℕ := Id.run do
  let mut hits := 0
  for i in [:xs.length] do
    for j in [i+1:xs.length+1] do
      if ((xs.take j).drop i).sum == g then hits := hits + 1
  return hits

def checkSum (xs : List ℤ) : IO Unit := do
  let n := xs.length
  let p := xs.map (· + 2)
  let quadruples := (xs.sublistsLen 4).map List.sum
  let sums := xs.sublists.map List.sum
  let signed := MergedSums.grow id 0 xs
  unless signed.cost ≤ MergedSums.budget n &&
      signed.value.flatMap (fun r => List.replicate r.2 r.1) == sums.mergeSort do
    throw (IO.userError s!"ordered subset sums {xs}")
  for g in (List.range 9).map (fun i => (i : ℤ) - 3) do
    let z := PrefixCounts.hashed g xs
    unless z.value == intervalCount xs g && z.cost == 2*n+1 do
      throw (IO.userError s!"hashed {xs} {g}")
    let w := PrefixCounts.twoPointers g p
    unless w.value == intervalCount p g && w.cost ≤ 2*n-1 do
      throw (IO.userError s!"pointers {p} {g}")
    let a := xs.take (n/2)
    let b := xs.drop (n/2)
    let m := MergedSums.meet a b g
    unless m.value == sums.count g &&
        m.cost ≤ MergedSums.budget a.length + MergedSums.budget b.length +
          (2^a.length + 2^b.length - 1) do
      throw (IO.userError s!"merged counts {xs} {g}")
    let q := FourSum.find xs.toArray g
    unless q.value.isSome == quadruples.contains g && q.cost ≤ n*(n-1) do
      throw (IO.userError s!"four-sum {xs} {g}")
    match q.value with
    | none =>
      unless q.cost == n*(n-1) do throw (IO.userError s!"four-sum failure {xs} {g}")
    | some (i,j,k,l) =>
      unless i < j && j < k && k < l && l < n && xs[i]!+xs[j]!+xs[k]!+xs[l]! == g do
        throw (IO.userError s!"four-sum positions {xs} {g} {q.value}")

def main : IO Unit := do
  for n in [:7] do
    for xs in (List.replicate n ([-1,0,2] : List ℤ)).sections do checkSum xs
  for n in [:11] do
    let m := MergedSums.meet (MergedSums.powers Neg.neg 2 n) (MergedSums.powers id 2 n) (-1)
    unless m.value == 0 && m.cost == 2*MergedSums.budget n + (2*2^n-1) do
      throw (IO.userError s!"interleaved halves {n}")
  for n in [:32] do
    let w := PrefixCounts.twoPointers 1 (List.replicate n 2)
    let m := MergedSums.meet (List.replicate n 0) (List.replicate n 0) 0
    unless m.value == 2^(n+n) && m.cost == n+n+1 && w.cost == 2*n-1 do
      throw (IO.userError s!"repeated keys {n}")
