module
public import AlgorithmAnalysis.Arithmetic
public meta import AlgorithmAnalysis.Arithmetic

@[expose] public section
open AlgorithmAnalysis

def main : IO Unit := do
  for b in [:100] do
    for a in [:200] do
      let z := Euclid.compute a b
      unless z.value == Nat.gcd a b && z.cost ≤ 2 * Nat.log 2 b + 1 do
        throw (IO.userError s!"Euclidean division {a} {b}")
  let mut previous := 0
  let mut current := 1
  for k in [:300] do
    let result := Fibonacci.fast k
    unless result.value == previous && result.cost == 3 * Nat.log 2 k do
      throw (IO.userError s!"doubling at {k}")
    let next := previous + current
    unless (Euclid.compute next current).cost == max k 1 do
      throw (IO.userError s!"Euclidean threshold {k}")
    previous := current
    current := next
    for x in [:6] do
      let a := Power.linear x k
      let b := Power.binary x k
      let ones := ((List.range 10).filter k.testBit).length
      unless a.value == x^k && b.value == a.value && a.cost == k-1 &&
          b.cost == Nat.log 2 k + ones - 1 && b.cost ≤ a.cost do
        throw (IO.userError s!"power {x} {k}")
