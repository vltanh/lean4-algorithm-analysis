module
public import AlgorithmAnalysis.Arithmetic.CoprimePairs
public import AlgorithmAnalysis.Arithmetic.Multiples
public import AlgorithmAnalysis.Arithmetic.Orbits
public import AlgorithmAnalysis.Arithmetic.SieveBounds
public meta import AlgorithmAnalysis.Arithmetic.CoprimePairs
public meta import AlgorithmAnalysis.Arithmetic.Multiples
public meta import AlgorithmAnalysis.Arithmetic.Orbits
public meta import AlgorithmAnalysis.Arithmetic.SieveBounds

@[expose] public section
open AlgorithmAnalysis

def sieves : IO Unit := do
  for n in [:101] do
    let labels := LinearSieve.build n
    let packed := DivisorTables.build n
    let plain := Sieve.full n
    let primes := ((List.range (n+1)).filter (fun p => decide p.Prime))
    let mut marks := 0
    for p in primes do
      for x in [p*p:n+1] do
        if x%p == 0 then marks := marks+1
    unless labels.value.primes.toList == primes &&
        labels.cost == 3*(n-1)-primes.length && packed.cost == labels.cost+n &&
        plain.cost == n+1+(n.sqrt-1)+marks do
      throw (IO.userError s!"sieve work at {n}")
    for x in [1:n+1] do
      let ds := (List.range (x+1)).filter (fun i => i != 0 && x%i == 0)
      let ps := ds.filter (fun p => decide p.Prime)
      let phi := ((List.range x).filter fun i => i.gcd x == 1).length
      let mu : ℤ := if ps.any (fun p => x%(p*p) == 0) then 0 else (-1)^ps.length
      unless DivisorTables.entry packed.value x == ⟨phi,mu,ds.length⟩ &&
          (x < 2 || (ps.head? == some (Sieve.read labels.value.factors 0 x) &&
          ps.head? == some (Sieve.read plain.value 0 x))) do
        throw (IO.userError s!"sieve at {n} and {x}")

def inclusion : IO Unit := do
  for a in [:8] do
    for b in [:8] do
      for c in [:8] do
        let xs := [a,b,c,4]
        let hits := (List.range 40).filter fun i => xs.any fun d => (i+1)%d == 0
        let z := Multiples.count 40 xs
        let ys := xs.map (· + 1)
        let p := CoprimePairs.count 8 ys
        let mut pairs := 0
        for i in [:ys.length] do
          for j in [i+1:ys.length] do
            if ys[i]!.gcd ys[j]! == 1 then pairs := pairs+1
        unless z.value == hits.length && z.cost == 15 && p.value == (pairs : ℤ) do
          throw (IO.userError s!"divisor counts on {xs}")

def necklaces : IO Unit := do
  for n in [1:9] do
    for q in [1:4] do
      let mut seen := 0
      for x in [:q^n] do
        let mut y := x
        let mut least := true
        for _ in [:n] do
          y := y/q + (y%q)*q^(n-1)
          if y < x then least := false
        if least then seen := seen+1
      unless (Orbits.necklaces n q).value == seen do
        throw (IO.userError s!"necklaces of length {n} with {q} colors")

def main : IO Unit := do
  sieves
  inclusion
  necklaces
