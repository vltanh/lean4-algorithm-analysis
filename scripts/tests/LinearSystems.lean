module
public import AlgorithmAnalysis.Arithmetic.Gaussian
public import AlgorithmAnalysis.Arithmetic.MatrixPower
public import AlgorithmAnalysis.Arithmetic.SpanningTrees
public import Mathlib.Algebra.Field.ZMod
public meta import AlgorithmAnalysis.Arithmetic.Gaussian
public meta import AlgorithmAnalysis.Arithmetic.MatrixPower
public meta import AlgorithmAnalysis.Arithmetic.SpanningTrees
public meta import Mathlib.Algebra.Field.ZMod

@[expose] public section
open AlgorithmAnalysis

def equation (i : ℕ) : Gaussian.Row (ZMod 3) 2 := ⟨![↑i,↑(i/3)],↑(i/9)⟩

def systems : IO Unit := do
  for i in [:27] do
    for j in [:27] do
      let rows := [equation i, equation j]
      let answer := Gaussian.eliminate rows
      unless answer.cost == 6 do
        throw (IO.userError s!"elimination cells for rows {i} and {j}")
      for a in [:3] do
        for b in [:3] do
          let u : Fin 2 → ZMod 3 := ![↑a,↑b]
          let valid := fun x : Fin 2 → ZMod 3 =>
            rows.all fun r => r.a 0 * x 0 + r.a 1 * x 1 == r.b
          match answer.value with
          | none =>
            if valid u then throw (IO.userError s!"lost a solution on rows {i} and {j}")
          | some f =>
            let x := f.assign u
            unless valid x.value && x.cost == (if f.free 0 then 0 else 1) &&
                (f.free 0 == false || u 0 == x.value 0) &&
                (f.free 1 == false || u 1 == x.value 1) &&
                (valid u == (List.ofFn x.value == List.ofFn u)) do
              throw (IO.userError s!"back substitution on rows {i} and {j}")

def powers : IO Unit := do
  for a in [:3] do
    for b in [:3] do
      let m : MatrixPower.Square ℕ 2 := Matrix.of ![![0,1],![a,b]]
      let mut left := (1,0)
      let mut right := (0,1)
      for k in [:12] do
        let z := MatrixPower.power m k
        let t := MatrixPower.term ![a,b] ![1,2] k
        unless z.value 0 0 == left.1 && z.value 0 1 == left.2 &&
            z.value 1 0 == right.1 && z.value 1 1 == right.2 &&
            t.value == left.1+2*left.2 && t.cost == z.cost+2 &&
            z.cost == 8 * Power.products k do
          throw (IO.userError s!"power {k} at {a} and {b}")
        let next := (a*left.1+b*right.1, a*left.2+b*right.2)
        left := right
        right := next

def trees : IO Unit := do
  for k in [:64] do
    let weight : MatrixTree.Weight ℤ 3 := fun i p =>
      let j := p.elim 3 Fin.val
      if k.testBit ((i.val+j)%6) then (i.val:ℤ)-j else 0
    let actual := MatrixTree.count weight
    let mut expected := 0
    for f in [:64] do
      let parent : MatrixTree.Parent 3 := fun i =>
        let j := f/4^i.val % 4
        if h : j < 3 then some ⟨j,h⟩ else none
      let mut w := 1
      for i in List.finRange 3 do
        if ((parent i).bind parent).bind parent |>.isSome then w := 0
        w := w * weight i (parent i)
      expected := expected + w
    unless expected == actual.value && actual.cost == 36 do
      throw (IO.userError s!"tree weights for {k}")
  for n in [:7] do
    unless (SpanningTrees.count ℤ (⊤ : SpanningTrees.Graph n)).value == ((n:ℤ)+1)^(n-1) do
      throw (IO.userError s!"complete graph at {n}")

def main : IO Unit := do
  systems
  powers
  trees
