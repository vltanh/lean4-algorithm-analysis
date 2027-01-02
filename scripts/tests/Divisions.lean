module
public import AlgorithmAnalysis.Arithmetic.Bezout
public import AlgorithmAnalysis.Arithmetic.FloorSum
public meta import AlgorithmAnalysis.Arithmetic.Bezout
public meta import AlgorithmAnalysis.Arithmetic.FloorSum

@[expose] public section
open AlgorithmAnalysis

def floors : IO Unit := do
  for d in List.range 9 do
    let m := d+1
    for x in List.range 17 do
      let a := (x : ℤ)-8
      for y in List.range 17 do
        let b := (y : ℤ)-8
        for n in List.range 14 do
          let z := FloorSum.interval (-4) ((n : ℤ)-4) m a b
          let want := (List.range n).foldl (fun t i => t + (a*((i:ℤ)-4)+b)/(m:ℤ)) 0
          unless z.value == want && z.cost ≤ FloorSum.limit m a &&
              (n < m || z.cost == FloorSum.limit m a) do
            throw (IO.userError s!"affine floors {m} {a} {b} {n}")

def main : IO Unit := do
  for a in List.range 8 do
    for b in List.range 8 do
      for i in List.range 6 do
        for j in List.range 6 do
          let r := (i : ℤ)-3
          let s := (j : ℤ)-3
          let p := a.lcm b
          let candidates := if p == 0 then [r,s] else (List.range p).map Int.ofNat
          let want := candidates.find? (fun x => x%a == r%a && x%b == s%b)
          unless (Bezout.canonical a b p r s).value == want do
            throw (IO.userError s!"congruences {a} {b} {r} {s}")
  floors
