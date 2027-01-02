module
public import AlgorithmAnalysis.Arithmetic.SequencePrediction
public import Mathlib.Algebra.Field.ZMod
public meta import AlgorithmAnalysis.Arithmetic.SequencePrediction
public meta import Mathlib.Algebra.Field.ZMod

@[expose] public section
open AlgorithmAnalysis RecurrenceDiscovery SequencePrediction

def agrees (n : ℕ) (a : ℕ → ZMod 2) (v : List (ZMod 2)) : Bool :=
  (List.range (n-v.length)).all fun t =>
    a (t+v.length) == ((v.zipIdx.map fun (x,i) => x*a (t+i)).sum)

def word (x i : ℕ) : ZMod 2 := if x.testBit i then 1 else 0

def exhaustive : IO Unit := do
  for n in [:7] do
    for x in [:2^n] do
      let result := learn (sample (word x) n)
      let v := List.ofFn (coefficients result.value)
      unless agrees n (word x) v && v.length ≤ n &&
          n*(n+1)/2 ≤ result.cost && result.cost ≤ n*(n+2) do
        throw (IO.userError s!"fit on {n} samples of {x}")
      for k in [:v.length] do
        for y in [:2^k] do
          if agrees n (word x) ((List.range k).map (word y)) then
            throw (IO.userError s!"order {k} works on {n} samples of {x}")

def sequences : IO Unit := do
  for x in [:81] do
    let a : ZMod 3 := ↑x
    let b : ZMod 3 := ↑(x/3)
    let mut u : ZMod 3 := ↑(x/9)
    let mut v : ZMod 3 := ↑(x/27)
    let w := a*u+b*v
    let data := ![u,v,w,a*v+b*w]
    for i in [:12] do
      let answer := predict data i
      unless answer.value == u && answer.cost ≤ 24+8*Power.products i+2 do
        throw (IO.userError s!"term {i} of sequence {x}")
      let next := a*u+b*v
      u := v
      v := next

def main : IO Unit := do
  exhaustive
  sequences
