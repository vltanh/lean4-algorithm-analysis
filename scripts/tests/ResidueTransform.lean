module
public import AlgorithmAnalysis.Advanced.NumberTransform
public import Mathlib.Algebra.Field.ZMod
public meta import AlgorithmAnalysis.Advanced.NumberTransform
public meta import Mathlib.Algebra.Field.ZMod

@[expose] public section
open AlgorithmAnalysis.NumberTransform
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def cyclicProducts : IO Unit := do
  let a : ℕ → ZMod 17 := fun i => ↑(i*i + 3*i + 1)
  let b : ℕ → ZMod 17 := fun i => ↑(2*i + 3)
  for k in [:5] do
    let w := (3 : ZMod 17)^(2^(4-k) : ℕ)
    let n := 2^k
    let t := ntt k w a
    let r := inverse k w t.value
    let z := convolve k w a b
    unless t.cost == n-1+k*n/2 && r.cost == t.cost+n &&
        z.cost == 2*(n-1)+3*(k*n/2)+2*n do
      throw (IO.userError s!"transform cost at depth {k}")
    for l in List.finRange (2^k) do
      let answer := ((List.range n).map fun i => a i * b ((l.val+n-i)%n)).sum
      unless z.value l == answer && r.value l == a l do
        throw (IO.userError s!"cyclic product at depth {k}, index {l.val}")

def ordinaryProducts : IO Unit := do
  for m in [:7] do
    for n in [:7] do
      let a : Fin m → ZMod 17 := fun i => ↑(i.val*i.val+1)
      let b : Fin n → ZMod 17 := fun i => ↑(2*i.val+3)
      let actual := polynomial 4 3 a b
      let mut expected := Array.replicate (m+n-1) (0 : ZMod 17)
      for i in List.finRange m do
        for j in List.finRange n do
          expected := expected.modify (i.val+j.val) (· + a i * b j)
      unless List.ofFn actual.value == expected.toList do
        throw (IO.userError s!"polynomial lengths {m} and {n}")

def main : IO Unit := do
  cyclicProducts
  ordinaryProducts
