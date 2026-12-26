module
public import AlgorithmAnalysis.DynamicProgramming.Cutting
public meta import AlgorithmAnalysis.DynamicProgramming.Cutting

@[expose] public section
open AlgorithmAnalysis.Cutting

abbrev Offer := ℕ × ℤ

/-- Enumerate all words of positive-width offers using at most the target
length in pieces. Keep only exact fills. -/
def fills (stock : List Offer) : ℕ → ℕ → List (List Offer)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | fuel+1, n+1 => stock.flatMap fun x =>
    if 0 < x.1 && x.1 ≤ n+1 then
      (fills stock fuel (n+1-x.1)).map (x :: ·)
    else []

def stocks : ℕ → List (List Offer)
  | 0 => [[]]
  | k+1 => (stocks k).flatMap fun xs =>
    [(0,8),(1,-2),(2,-7),(2,3),(3,5),(4,0),(7,9)].map (· :: xs)

def check (stock : List Offer) (n : ℕ) : IO Unit := do
  let choices := fills stock n n
  let prices := choices.map revenue
  let cheap := solve Prod.fst Prod.snd stock n
  let best := rod stock n
  let coins := change (stock.map Prod.fst) n
  let trials := n*stock.length
  unless cheap.cost == trials && best.cost == trials && coins.cost == trials do
    throw (IO.userError s!"trial charges for {stock} at {n}")
  unless cheap.value.map revenue == prices.min? &&
      best.value.map revenue == prices.max? &&
      coins.value.map List.length == (choices.map List.length).min? do
    throw (IO.userError s!"optimal scores for {stock} at {n}")
  for xs in cheap.value.toList ++ best.value.toList do
    unless choices.contains xs do throw (IO.userError s!"invalid plan {xs} for {stock} at {n}")
  for xs in coins.value.toList do
    unless choices.any (fun ys => ys.map Prod.fst == xs) do
      throw (IO.userError s!"invalid change {xs} for {stock} at {n}")

def main : IO Unit := do
  for k in [:4] do
    for stock in stocks k do
      for n in [:8] do check stock n
  IO.println "Exact change, minimum price and maximum revenue checks passed"
