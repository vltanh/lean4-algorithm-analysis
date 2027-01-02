module
public import AlgorithmAnalysis.Graphs.Flow.MinCost
public import AlgorithmAnalysis.Graphs.Flow.Circulation
public meta import AlgorithmAnalysis.Graphs.Flow.MinCost
public meta import AlgorithmAnalysis.Graphs.Flow.Circulation

@[expose] public section
open AlgorithmAnalysis

def assignments : {m : ℕ} → (Fin m → ℕ) → List (MinCost.Flow m)
  | 0, _ => [Fin.elim0]
  | m+1, cap =>
    let rest := assignments (m := m) (fun e => cap e.succ)
    (List.range (cap 0 + 1)).flatMap fun i =>
      rest.map fun f => Fin.cases (motive := fun _ => ℤ) i f

def valid {n m : ℕ} (G : MinCost.Network n m) (d : Fin n → ℤ) (f : MinCost.Flow m) : Bool :=
  let es := List.finRange m
  es.all (fun e => 0 ≤ f e && f e ≤ G.cap e) &&
  (List.finRange n).all fun v =>
    let incoming := ((es.filter fun e => G.y e == v).map f).sum
    let outgoing := ((es.filter fun e => G.x e == v).map f).sum
    incoming + d v == outgoing

def check {n m : ℕ} (G : MinCost.Network n m) (ds : List (Fin n → ℤ)) : IO Unit := do
  let flows := assignments G.cap
  let price := fun f : MinCost.Flow m => ((List.finRange m).map fun e => G.w e * f e).sum
  for d in ds do
    let expected := ((flows.filter (valid G d)).map price).min?
    let r := MinCost.solve G d
    unless r.value.map price == expected && r.value.all (valid G d) &&
        r.cost ≤ MinCost.excess G d (MinCost.start G) * (n*(2*m)) do
      throw <| IO.userError s!"prices {List.ofFn G.w} {List.ofFn G.cap} {List.ofFn d} {expected}"

def checkCirculation : IO Unit := do
  let entries : List ℤ := [-2,-1,0,1,2]
  for (a,b) in entries.product entries do
    for (c,d) in entries.product entries do
      let l : Flow.Mat 2 := ![![-1,a],![c,1]]
      let u : Flow.Mat 2 := ![![0,b],![d,3]]
      let r := Circulation.solve l u
      let expected := decide (max a c ≤ min b d)
      let ok := fun f : Flow.Mat 2 =>
        f 0 1 == f 1 0 && (List.finRange 2).all fun i =>
          (List.finRange 2).all fun j => l i j ≤ f i j && f i j ≤ u i j
      unless r.value.isSome == expected && r.value.all ok &&
          r.cost ≤ (Circulation.total l).toNat do
        throw <| IO.userError s!"bounds {a} {b} {c} {d}"

def main : IO Unit := do
  for mask in List.range 64 do
    let G : MinCost.Network 3 6 := {
      x := ![0,0,1,2,1,2]
      y := ![1,1,2,0,0,2]
      w := ![1,-2,3,-4,1,-3]
      cap := fun i => if mask.testBit i.val then 1 else 0 }
    check G [![0,0,0],![1,0,-1],![-1,1,0],![2,-1,-1],![1,0,1]]
  check (n := 4) (m := 6)
    { x := ![0,0,1,1,2,2], y := ![1,2,2,3,3,1],
      cap := ![2,1,2,2,1,2], w := ![0,2,-7,3,1,2] }
    ((List.range 5).map (MinCost.need 0 3))
  checkCirculation
