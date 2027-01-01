module
public import AlgorithmAnalysis.DynamicProgramming.Fractional
public meta import AlgorithmAnalysis.DynamicProgramming.Fractional

@[expose] public section
open AlgorithmAnalysis.Fractional

/-- Enumerate loads in half-unit increments on a half-integer instance. -/
def brute : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 0
  | (available,value) :: xs, c =>
    (List.range (min available c + 1)).foldl
      (fun best w => max best (value * w / 2 + brute xs (c-w))) 0

def check (xs : List (ℕ × ℚ)) (k : ℕ) : IO Unit := do
  let items : List Item := xs.map fun (w,p) => ⟨w/2,p⟩
  let c : ℚ := (k : ℚ) / 2
  let a := solve items c
  let plan := a.value
  let n := xs.length
  let h := Nat.clog 2 n
  unless gain plan.loads == brute xs k && plan.price ≥ 0 && used plan.loads ≤ c &&
      gain plan.loads == ceiling items c plan.price &&
      plan.loads.all (fun (item,w) => 0 ≤ w && w ≤ item.weight) &&
      (plan.loads.map Prod.fst).isPerm items &&
      a.cost + 2^h ≤ n*h + 1 + n && (scan (order items).value c).cost == n do
    throw (IO.userError s!"fractional knapsack {repr xs} {k}")

def main : IO Unit := do
  let offers : Array (ℕ × ℚ) := #[(0,2),(2,0),(1,2/3),(2,2/3),(4,7/3),(3,3)]
  for n in [:5] do
    for code in [:offers.size ^ n] do
      let xs := (List.range n).map fun i => offers[(code / offers.size ^ i) % offers.size]!
      for k in [0,1,4,7,17] do check xs k
