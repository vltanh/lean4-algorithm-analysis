module
public import AlgorithmAnalysis.Sequences.ZAlgorithm
public meta import AlgorithmAnalysis.Sequences.ZAlgorithm

@[expose] public section
open AlgorithmAnalysis.ZAlgorithm

def words (n : ℕ) :=
  (List.range (n+1)).flatMap fun k =>
    (List.range (2^k)).map fun bits => (List.range k).map bits.testBit

def main : IO Unit := do
  for xs in words 9 do
    let t := xs.toArray
    let z := build t
    let expected := (List.range xs.length).map fun i =>
      if i = 0 then 0 else ((xs.zip (xs.drop i)).takeWhile fun (a,b) => a == b).length
    unless z.value.toList == expected && z.cost ≤ 2 * xs.length - 3 do
      throw (IO.userError s!"prefix lengths {xs}")
    let ps := (List.range xs.length).map (·+1)
    let good := ps.filter fun p => xs.take (xs.length-p) == xs.drop p
    unless (periods t).value == good do throw (IO.userError s!"periods {xs}")
    for p in words 4 do
      let hits := occurrences p.toArray t
      let brute := (List.range (xs.length+1)).filter fun i => p.isPrefixOf (xs.drop i)
      unless hits.value == brute && hits.cost ≤ 2*(xs.length+p.length)-3 do
        throw (IO.userError s!"occurrences {xs} {p}")
  for k in [:150] do
    unless (build (witness false true k)).cost == 2*(k+2)-3 do
      throw (IO.userError s!"sharpness {k}")
