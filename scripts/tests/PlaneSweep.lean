module
public import AlgorithmAnalysis.Advanced.Orthogonal
public import AlgorithmAnalysis.Advanced.RectangleUnion
public meta import AlgorithmAnalysis.Advanced.Orthogonal
public meta import AlgorithmAnalysis.Advanced.RectangleUnion

@[expose] public section
open AlgorithmAnalysis SlabSweep Orthogonal RectangleUnion

def levels : List ℤ := [-1,0,1]

def boxes : List Box := levels.flatMap fun x =>
  levels.flatMap fun y => levels.flatMap fun u => levels.map fun v => ⟨x,y,u,v⟩

def bars : List Horizontal :=
  levels.flatMap fun x => levels.flatMap fun u => levels.map fun y => ⟨x,u,y⟩

def probes : List Vertical :=
  levels.flatMap fun x => levels.flatMap fun y => levels.map fun v => ⟨x,y,v⟩

def checkArea (bs : List Box) : IO Unit := do
  let mut size := 0
  for x in levels do
    for y in levels do
      if bs.any (fun b => decide (b.contains x y)) then size := size+1
  let result := area bs
  unless result.value == size && result.cost ≤ budget (2*bs.length) do
    throw (IO.userError s!"rectangle union of {repr bs}, expected {size}, got {result.value}")

def checkHits (hs : List Horizontal) (vs : List Vertical) : IO Unit := do
  let amount := (crossings hs vs).length
  let result := count hs vs
  unless result.value == amount && result.cost ≤ budget (2*hs.length+vs.length) do
    throw (IO.userError s!"crossings of {repr hs} and {repr vs}, expected {amount}, got {result.value}")

def checkTree : IO Unit := do
  let ys : List ℤ := [3,1,-1,0,3,-3,2,0]
  let a := (compress ys).value
  let rows : List ℤ := [-3,-2,-1,0,1,2]
  let mut t := Tree.fill 0
  let mut f := fun _ : ℤ => (0 : ℤ)
  for delta in ([1,2,-1,0,-2] : List ℤ) do
    for l in ys do
      for r in ys do
        let old := (rows.map (fun y => if l ≤ y ∧ y < r then f y else 0)).sum
        let z := Tree.run a l r delta a.height 0 t
        unless z.value.2 == old && z.cost ≤ 2*a.height do
          throw (IO.userError s!"tree query at {l}, {r}")
        t := z.value.1
        let previous := f
        f := fun y => if l ≤ y ∧ y < r then previous y + delta else previous y
        let depths := rows.map f
        let s := Tree.read a a.height 0 t
        unless some s.low == depths.min? && s.weight == depths.count s.low &&
            s.total == depths.sum do
          throw (IO.userError s!"summary of {depths}")

def main : IO Unit := do
  checkTree
  checkArea []
  checkArea boxes
  for a in boxes do
    for b in boxes do
      checkArea [a,b]
  checkHits [] []
  checkHits bars []
  checkHits [] probes
  checkHits bars probes
  for h in bars do
    for v in probes do
      checkHits [h] [v]
      checkHits [h,h,⟨-1,1,0⟩] [v,v,⟨0,1,-1⟩]
  let huge : ℤ := 10^80
  let large := area [⟨-huge,-huge,0,huge⟩,⟨huge,huge,0,-huge⟩]
  unless large.value == (4*huge^2).toNat do
    throw (IO.userError "large coordinates")
