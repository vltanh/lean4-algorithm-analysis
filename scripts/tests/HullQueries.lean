module
public import AlgorithmAnalysis.Advanced.Calipers
public meta import AlgorithmAnalysis.Advanced.Calipers

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.ConvexChains

abbrev Point := Taxicab.Point

def grid : List Point :=
  let c : List ℤ := [-1,0,1]
  c.flatMap fun i => c.map fun j => (i,j)

def diameterCheck (a b : Point) (xs : List Point) : IO Unit := do
  let ps := a::b::xs
  let ans := indexed a b xs
  let (i,j) := ans.value
  let n := ps.length
  unless i < n && j < n && i != j && ans.cost ≤ n*Nat.clog 2 n + 8*n-5 do
    throw (IO.userError s!"invalid positions or cost {ans.value} in {ps}")
  let best := distanceSq ps[i]! ps[j]!
  unless ps.all (fun x => ps.all (fun y => decide (distanceSq x y ≤ best))) do
    throw (IO.userError s!"diameter {best} in {ps}")

def dot (d p : Point) := d.1*p.1 + d.2*p.2

def support (d : Point) (xs : List Point) := (xs.map (dot d)).max?

def additionCheck (a : Point) (xs : List Point) (b : Point) (ys : List Point) : IO Unit := do
  let p := (prepare a xs).value
  let q := (prepare b ys).value
  let z := minkowski p q
  let sums := (a::xs).flatMap fun x => (b::ys).map fun y => x+y
  let nodes := z.value.nodes
  unless z.cost == p.edges + q.edges && nodes.all sums.contains do
    throw (IO.userError "invalid pair of supporting sites")
  for d in grid do
    unless support d nodes == support d sums do
      throw (IO.userError s!"sum support in direction {d}")
  unless (farthest z.value).cost == 2*z.value.edges do
    throw (IO.userError "unexpected caliper cost")

def main : IO Unit := do
  for a in grid do
    diameterCheck a a []
    for b in grid do
      additionCheck a [] b []
      for c in grid do
        for d in grid do
          diameterCheck a b [c,d]
          additionCheck a [b,(0,0)] c [d,(0,1)]
