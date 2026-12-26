module
public import AlgorithmAnalysis.Sequences.Boundary
public meta import AlgorithmAnalysis.Sequences.Boundary

@[expose] public section
open AlgorithmAnalysis.Boundary

def checkVectors : IO Unit := do
  for a in [:5] do
    for b in [:5] do
      for c in [:5] do
        for d in [:5] do
          let xs := List.replicate a 1 ++ List.replicate b 2 ++
                    List.replicate c 4 ++ List.replicate d 7
          let v := xs.toArray.toVector
          for x in [:10] do
            let l := (xs.filter fun n => n < x).length
            let u := (xs.filter fun n => n ≤ x).length
            let z := locate v x
            unless z.value == (l,u) && (z.value.2-z.value.1 == xs.count x) &&
                (decide (z.value.1 < z.value.2) == xs.contains x) &&
                z.cost ≤ 2*Nat.clog 2 (xs.length+1) do
              throw <| IO.userError s!"vector {xs} key {x} range {z.value} cost {z.cost}"
  IO.println "sorted vector checks passed"

def checkProbes : IO Unit := do
  for n in [:130] do
    for a in [:n+3] do
      let p := fun i : Nat => decide (a ≤ i)
      let e := exponential p n
      unless e.value == min a n && e.cost ≤ 2*Nat.clog 2 (e.value+1)+1 do
        throw <| IO.userError s!"doubling length {n} target {a} got {e.value} cost {e.cost}"
      for s in [0,1,7] do
        let z := binary p s n
        let r := linear p s n
        let tree := (binaryTree s n).run p
        let index := min (s+n) (max s a)
        unless tree.value == z.value && tree.cost == z.cost && z.value == index && r.value == index &&
            r.cost == min n (index+1-s) &&
            z.cost ≤ Nat.clog 2 (n+1) &&
            (binary (fun _ => false) s n).cost == Nat.clog 2 (n+1) do
          throw <| IO.userError s!"probe start {s} length {n} target {a}"
  for n in [:11] do
    for mask in [:2^n] do
      let p := fun i => mask.testBit i
      let r := linear p 0 n
      let i := ((List.range n).filter p).headD n
      unless r.value == i && r.cost == min n (i+1) do
        throw <| IO.userError s!"linear length {n} mask {mask}"
  IO.println "threshold and arbitrary linear search checks passed"

def main : IO Unit := do
  checkVectors
  checkProbes
