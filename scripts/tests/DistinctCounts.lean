module
public import AlgorithmAnalysis.DataStructures.OfflineDistinct
public import AlgorithmAnalysis.Sequences.MoDistinct
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.DataStructures.OfflineDistinct
public meta import AlgorithmAnalysis.Sequences.MoDistinct
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def exact (xs : List ℕ) (q : ℕ × ℕ) :=
  ((xs.drop q.1).take (q.2-q.1)).eraseDups.length

def main : IO Unit := do
  for n in [:6] do
    let ranges := (List.range (n+1)).flatMap fun r => (List.range (r+1)).map (·,r)
    let qs := (0,n) :: ranges.reverse ++ [(0,n),(n,n),(0,0)]
    for xs in (List.replicate n (List.range 3)).sections do
      let s := OfflineDistinct.solve 3 xs qs
      let idx := Distinct.index n xs
      unless s.value.size == n+1 && s.cost .write == idx.cost &&
          s.cost .read == (qs.map fun p => RankCarry.pop p.1).sum do
        throw (IO.userError s!"sweep cost {xs}")
      for r in [:n+1] do
        let ask := qs.filter (fun p => p.2 == r)
        let want := ask.map fun p => Int.ofNat (exact xs p)
        unless s.value[r]! == want do throw (IO.userError s!"bucket {xs} {r}")
      for b in [1,2,5] do
        let z := MoDistinct.solve 3 b xs.toArray qs
        let scheduled := (Mo.schedule b qs).value
        unless z.value == scheduled.map (fun p => (p,exact xs p)) &&
            z.cost == MoGrid.walk (0,0) scheduled && z.cost ≤ Mo.budget n b qs.length do
          throw (IO.userError s!"moving window {xs} {b}")
      let deep := MoDistinct.visit xs.toArray (0,0) (MoDistinct.zero 3) qs
      unless deep.value == qs.map (fun p => (p,exact xs p)) &&
          deep.cost == MoGrid.walk (0,0) qs do
        throw (IO.userError s!"endpoint reversal {xs}")
