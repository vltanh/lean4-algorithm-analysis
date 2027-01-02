module
public import AlgorithmAnalysis.DataStructures.Distinct
public import AlgorithmAnalysis.DataStructures.LiChao
public import AlgorithmAnalysis.DynamicProgramming.SquaredJumps
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.DataStructures.Distinct
public meta import AlgorithmAnalysis.DataStructures.LiChao
public meta import AlgorithmAnalysis.DynamicProgramming.SquaredJumps
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def envelopes : IO Unit := do
  let choices : List LiChao.Line := [⟨1,0⟩,⟨-1,0⟩,⟨1,-2⟩,⟨0,1⟩,⟨3,3⟩]
  for xs in (List.replicate 4 (List.range 5)).sections do
    let lines := xs.map fun i => (choices[i]?).getD ⟨0,0⟩
    let t := LiChao.build (-4) 3 lines
    for i in List.range 8 do
      let x := (i : ℤ)-4
      let want := lines.foldl (fun z f => min z (LiChao.eval f x)) 40
      unless (LiChao.query (-4) x 40 3 t.value).value == want do
        throw (IO.userError s!"envelope {xs} {x}")

def checkLines (ops : List MonotoneHull.Request) : IO Unit := do
  let mut lines : List LiChao.Line := []
  let mut want : List (Option ℤ) := []
  let mut coords : List ℤ := []
  for op in ops do
    match op with
    | .add f => lines := f::lines
    | .ask x =>
      coords := x::coords
      want := (lines.map (LiChao.eval · x)).min? :: want
  let z := MonotoneHull.solve ops
  let got := List.zipWith (fun x f => f.map (LiChao.eval · x)) coords.reverse z.value
  unless z.value.length == coords.length && got == want.reverse &&
      z.cost .inspect ≤ ops.length + lines.length && z.cost .copy ≤ lines.length do
    throw (IO.userError s!"line queries {repr ops}")

def monotone : IO Unit := do
  let options : List LiChao.Line :=
    [⟨3,-1⟩,⟨1,0⟩,⟨1,2⟩,⟨0,-3⟩,⟨0,1⟩,⟨-1,0⟩,⟨-3,4⟩]
  for seq in (List.replicate 4 options).sections do
    let lines := seq.mergeSort (fun f g => decide (g.slope ≤ f.slope))
    let adds := lines.map MonotoneHull.Request.add
    let asks := [-4,-1,0,0,1,2,5].map MonotoneHull.Request.ask
    checkLines (adds ++ asks)
    checkLines ((List.zipWith (fun a b => [a,b]) asks adds).flatten ++ asks.drop adds.length)
  let family := (List.range 120).map fun i =>
    MonotoneHull.Request.add ⟨-2*(i:ℤ),(i:ℤ)^2⟩
  checkLines (family ++ ((List.range 125).map (fun i => .ask i)))
  checkLines (family ++ [.add ⟨-240,-30000⟩,.ask 0])

def jumpPlans : IO Unit := do
  for n in List.range 6 do
    for hs in (List.replicate n ([-1,0,1,3] : List ℤ)).sections do
      let xs := hs.mergeSort
      let routes := xs.sublists.map (fun ys => ((-1)::ys) ++ [4])
      for fee in ([-3,0,2,17] : List ℤ) do
        let costs := routes.map fun ys =>
          ((ys.zip ys.tail).map fun (s,t) => (t-s)^2+fee).sum
        let z := SquaredJumps.solve fee (-1) 4 xs
        unless some z.value == costs.min? && z.cost .inspect ≤ 3*n+2 &&
            z.cost .copy ≤ n+1 do
          throw (IO.userError s!"jump plan {xs} {fee}")

def main : IO Unit := do
  monotone
  jumpPlans
  for n in List.range 6 do
    for xs in (List.replicate n (List.range 3)).sections do
      let t := (Distinct.index n xs).value
      unless t.marks + xs.eraseDups.length == 2*n do
        throw (IO.userError s!"marker count {xs}")
      for r in List.range (n+1) do
        for l in List.range (r+1) do
          let want : ℤ := ((xs.take r).drop l).eraseDups.length
          unless (Distinct.fast t l r).value == want &&
              (Distinct.query t n l r).value == want do
            throw (IO.userError s!"version {xs} {l} {r}")
  envelopes
