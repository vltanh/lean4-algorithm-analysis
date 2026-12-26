module
public import AlgorithmAnalysis.Profile.Prices.Blocks
public meta import AlgorithmAnalysis.Profile.Prices.Blocks

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Profile AlgorithmAnalysis.Profile.Blocks

def testSchedules {d : ℕ} (b : V d) (axes : List (Fin d)) : IO Unit := do
  let xs := (List.range (3^d)).map fun code (i : Fin d) => code / 3^i.val % 3
  let inside := xs.filter fun x => decide (x ≤ b)
  let keys := inside.filter fun x => total x == total b / 2
  let mut net := 0
  for y in keys do
    let z := Blocks.compile b axes y
    net := net + z.cost
    let suffix := [y, b, b]
    let r := build y suffix
    let w := rates b suffix
    unless (List.finRange d).all (fun i => r.value.1 i == axisRoom b y w i) do
      throw (IO.userError "cached axis rewards")
    for x in xs do
      let v := Blocks.eval x r.value.2
      unless v.cost == d * suffix.length && v.value + fee w (x ⊓ y) == fee w x do
        throw (IO.userError "repeated targets and nonzero start")
      let u := Blocks.eval x z.value
      unless u.cost == z.cost && u.value == probe b axes y x do
        throw (IO.userError s!"compiled response {d}")
  unless net == d * inside.length do throw (IO.userError "schedule partition")
  for code in [:16] do
    let a := inside.filter fun x => code.testBit (total x)
    let r := xs.filter fun x => (15 - code).testBit (total x)
    let result := Blocks.test b axes a.toFinset r.toFinset
    let expected := a.all fun x => r.any fun y => decide (x ≤ y)
    unless result == expected && result == Profile.test b axes a.toFinset r.toFinset do
      throw (IO.userError s!"profile comparison {d} {code}")

def main : IO Unit := do
  for d in [:3] do
    for mask in [:3^d] do
      let b : V d := fun i => mask / 3^i.val % 3
      testSchedules b (List.finRange d)
      testSchedules b ((List.finRange d).reverse ++ List.finRange d)
  let m : ℕ := 100000000
  let v (k : ℕ) : V 3 := fun i => if i.val < k then m else 0
  let z := build 0 [v 1, v 2, v 3]
  let full := Blocks.eval (fun _ => 2*m) z.value.2
  let half := Blocks.eval (fun i => if i.val = 0 then m/2 else 0) z.value.2
  unless z.cost == 9 && full.cost == 9 && half.cost == 9 && full.value + 1 == (m+1)^3 &&
      half.value == (m/2)*(m+1)^2 do throw (IO.userError "large caps")
  IO.println "Block compilation and evaluation checks passed"
