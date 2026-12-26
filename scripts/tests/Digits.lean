module
public import AlgorithmAnalysis.Profile.Prices.Digits
public meta import AlgorithmAnalysis.Profile.Prices.Digits

@[expose] public section
open AlgorithmAnalysis.Profile

def checkChain {n : ℕ} (p b : Fin n → ℕ) (l : List (Fin n → ℕ)) : IO Unit := do
  let axes := List.finRange n
  let points := p :: l
  let once := axes.all fun i => decide ((points.map (· i)).eraseDups.length ≤ 2)
  let bits := axes.all fun i => decide (b i ≤ p i + 1)
  let ranks := points.map total
  let sat := (List.range (total b - total p + 1)).all fun r => ranks.contains (total p + r)
  let w := rates b l
  let span := fee w b - fee w p + 1
  let count := digits p l
  let top := 2 ^ (total b - total p)
  unless decide (span ≤ count) && decide (count ≤ top) &&
      ((span == count) == once) && ((count == top) == sat) &&
      ((span == top) == (bits && sat)) && decide (fee w b < 2 ^ total b) do
    throw (IO.userError s!"ranks {ranks} top {total b} fee {span} digits {count}")

def main : IO Unit := do
  for n in [:3] do
    for mask in [:3^(3*n)] do
      let inc := fun k (i : Fin n) => mask / 3^(k*n+i.val) % 3
      let p : Fin n → ℕ := fun i => (mask + i.val) % 2
      let t := p + inc 0
      let u := t + inc 1
      let b := u + inc 2
      checkChain p b [t,u]
      checkChain p b [t,u,b]
  checkChain (n := 1) 0 (fun _ => 7) []
  checkChain (n := 2) 0 (fun _ => 4) [0,0,fun _ => 4]
  let b : Fin 5 → ℕ := fun _ => 1
  let l := (List.range 6).map fun k (i : Fin 5) => if i.val < k then 1 else 0
  checkChain 0 b l
  unless fee (rates b l) b == 31 do throw (IO.userError "saturated Boolean chain")
  IO.println "Chain price and saturation checks passed"
