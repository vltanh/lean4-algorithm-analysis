module
public import AlgorithmAnalysis.Advanced.PointLocation
public meta import AlgorithmAnalysis.Advanced.PointLocation

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Lattice Taxicab

def grid (r : ℕ) : List Point :=
  let coords := (List.range (2*r+1)).map fun k => (k : ℤ)-r
  coords.flatMap fun i => coords.map fun j => (i,j)

def contains (a b c p : Point) : Bool :=
  0 ≤ triangle a b p && 0 ≤ triangle b c p && 0 ≤ triangle c a p

def reference (ps : List Point) (inside : Point → Bool) (grid : List Point) : IO Unit := do
  let mut inner := 0
  let mut border := 0
  for p in grid do
    let expected :=
      if (outline ps).any (fun e => decide (OnEdge e.1 e.2 p)) then PointLocation.Position.boundary
      else if inside p then .inside else .outside
    if expected == .inside then inner := inner+1
    if expected == .boundary then border := border+1
    let answer := PointLocation.locate ps p
    unless answer.value == expected && answer.cost == ps.length do
      throw (IO.userError s!"location of {p} in {ps}")
  let result := latticePoints ps
  unless result.value == (inner,border) do
    throw (IO.userError s!"lattice counts in {ps}")

def main : IO Unit := do
  let vertices := grid 1
  let probes := grid 2
  for a in vertices do
    for b in vertices do
      let hits := probes.filter (fun p => decide (OnEdge a b p))
      unless hits.length == steps a b+1 do throw (IO.userError s!"segment {a} to {b}")
      for c in vertices do
        if 0 < triangle a b c then
          reference [a,b,c] (contains a b c) probes
          reference [c,b,a] (contains a b c) probes
  let a : Point := (-3,-3)
  let b : Point := (3,-3)
  let d : Point := (-3,3)
  let region := grid 4
  for c in grid 2 do
    let inside := fun p => contains c a b p || contains a c d p
    reference [a,b,c,d] inside region
    reference [a,d,c,b] inside region
