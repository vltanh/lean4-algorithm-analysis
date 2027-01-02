module
public import AlgorithmAnalysis.Arithmetic.Factorials
public import AlgorithmAnalysis.Arithmetic.Mask
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.Arithmetic.Factorials
public meta import AlgorithmAnalysis.Arithmetic.Mask
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

section
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

def main : IO Unit := do
  let t := (Factorials.build (ZMod 7) 6).value
  for n in List.range 7 do
    let words := (List.replicate n (List.range 3)).sections
    for a in List.range (n+1) do
      for b in List.range (n-a+1) do
        let freq := [a,b,n-a-b]
        let count := (words.filter (fun w => w.count 0 == a && w.count 1 == b)).length
        unless (Factorials.arrangements t freq).value == (count : ZMod 7) do
          throw (IO.userError s!"word multiplicities {freq}")
  for xs in (List.replicate 4 (List.range 3)).sections do
    for ys in (List.replicate 4 (List.range 3)).sections do
      let make (l : List ℕ) : Mask.Dense (ZMod 7) 2 :=
        .node (.node (.cell l[0]!) (.cell l[1]!)) (.node (.cell l[2]!) (.cell l[3]!))
      let z := Mask.scaled 2 (make xs) (make ys)
      for i in List.range 4 do
        let want := (List.range 4).foldl (fun a j => a + xs[j]! * ys[i ^^^ j]!) 0
        let bit := fun j : ℕ => decide (i / 2^(1-j) % 2 = 1)
        unless Mask.entry z.value bit == (want : ZMod 7) do
          throw (IO.userError s!"Walsh {xs} {ys} {i}")
end
