module
public import AlgorithmAnalysis.Sequences.MaxSegment
public meta import AlgorithmAnalysis.Sequences.MaxSegment

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.MaxSegment

def words : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => [-3::xs, 0::xs, 2::xs]

def reference (xs : List ℤ) : ℤ :=
  (xs.tails.flatMap List.inits).foldl (fun a t => max a t.sum) 0

def required (xs : List ℤ) : Option ℤ :=
  (((xs.tails.flatMap List.inits).filter (· != [])).map List.sum).max?

def check (xs : List ℤ) (t : Index) : IO Unit := do
  let n := xs.length
  let scan := kadane xs
  unless scan.value == reference xs && scan.cost == 2*n do
    throw (IO.userError s!"scan of {xs}")
  for i in [:n+2] do
    for j in [:n+2] do
      let out := query t i j
      unless out.value == reference ((xs.take j).drop i) && out.cost ≤ budget n do
        throw (IO.userError s!"query {i} {j} on {xs} gave {repr out}")

def main : IO Unit := do
  for n in [:6] do
    for xs in words n do
      let t := build xs
      let someSegment := nonempty xs
      unless someSegment.value == required xs && someSegment.cost == 2*(n-1) do
        throw (IO.userError s!"nonempty optimum of {xs}")
      unless t.cost == setup n do throw (IO.userError "build charge")
      check xs t.value
      for k in [:n+2] do
        let changed := MaxSegment.replace t.value k 1
        unless changed.cost == (if k < n then 1 + 4*Nat.clog 2 n else 0) do
          throw (IO.userError "replacement charge")
        check (xs.set k 1) changed.value
  IO.println "Maximum segment scan, clipped queries and replacement checks passed"
