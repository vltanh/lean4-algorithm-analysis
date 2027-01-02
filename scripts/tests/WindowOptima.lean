module
public import AlgorithmAnalysis.Sequences.DistinctWindow
public import AlgorithmAnalysis.Sequences.Histogram
public import AlgorithmAnalysis.Sequences.LengthBounded
public meta import AlgorithmAnalysis.Sequences.DistinctWindow
public meta import AlgorithmAnalysis.Sequences.Histogram
public meta import AlgorithmAnalysis.Sequences.LengthBounded

@[expose] public section
open AlgorithmAnalysis

def checkDistinct (xs : List ℕ) : IO Unit := do
  let mut start := 0
  let mut width := 0
  let mut area := 0
  for i in [:xs.length] do
    for j in [i+1:xs.length+1] do
      let ys := (xs.take j).drop i
      if ys.eraseDups.length == j-i && width < j-i then
        start := i
        width := j-i
      area := max area ((ys.min?.getD 0)*(j-i))
  let d := DistinctWindow.longest xs
  let r := Histogram.largest xs
  unless d.value == ⟨start,width⟩ && d.cost == 2*xs.length do
    throw (IO.userError s!"distinct {xs} {repr d.value}")
  unless r.value == area && r.cost == 2*xs.length do
    throw (IO.userError s!"histogram {xs} {r.value}")

def checkSum (xs : List ℤ) : IO Unit := do
  for k in [:xs.length+2] do
    let z := TrailingMin.minima k xs
    let windows := (List.range xs.length).map fun i => ((xs.take (i+1)).drop (i-k)).min?
    unless z.value == windows && z.cost .test ≤ MonotoneWindow.limit (k+1) xs.length &&
        z.cost .copy ≤ xs.length-k do
      throw (IO.userError s!"trailing minima {xs} {k}")
  for lo in [:xs.length+2] do
    for hi in [:xs.length+3] do
      let mut expected : Option ℤ := none
      for i in [:xs.length+1] do
        for j in [i+lo:min (xs.length+1) (i+hi+1)] do
          let s := ((xs.take j).drop i).sum
          expected := expected.elim (some s) (fun z => some (max z s))
      let z := LengthBounded.solve lo hi xs
      unless z.value == expected do
        throw (IO.userError s!"length range {xs} {lo} {hi} {z.value} {expected}")
      let m := xs.length+1-lo
      unless z.cost .test ≤ MonotoneWindow.limit (hi-lo+1) m + (m-1) &&
          z.cost .copy ≤ m-(hi-lo) do
        throw (IO.userError s!"length cost {xs} {lo} {hi}")

def main : IO Unit := do
  for n in [:7] do
    for xs in (List.replicate n [0,1,3]).sections do
      checkDistinct xs
      checkSum (xs.map fun x => (x : ℤ)-1)
  for n in [:29] do
    for lo in [:n+1] do
      for k in [:10] do
        let p := MonotoneWindow.pattern (0:ℤ) 1 (k+1) 0 (n-lo)
        let xs := LengthBounded.differences 0 p ++ List.replicate lo 0
        let z := LengthBounded.solve lo (lo+k+1) xs
        let m := n+1-lo
        unless z.cost .test == MonotoneWindow.limit (k+2) m + (m-1) do
          throw (IO.userError s!"sharp comparisons {n} {lo} {k}")
