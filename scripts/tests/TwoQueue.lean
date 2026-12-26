module
public import AlgorithmAnalysis.Sequences.Coding.TwoQueue
public meta import AlgorithmAnalysis.Sequences.Coding.TwoQueue

@[expose] public section
open AlgorithmAnalysis.Huffman AlgorithmAnalysis.Huffman.TwoQueue

/-- Optimize over bipartitions of every subset of the symbol positions. -/
def queueOracle (ws : List ℕ) : ℕ := Id.run do
  let mut dp := #[0]
  for s in [1:2^ws.length] do
    let mut total := 0
    for i in [:ws.length] do
      if s.testBit i then total := total + ws[i]!
    let mut best : Option ℕ := none
    for a in [1:s] do
      if a &&& s == a then
        let candidate := total + dp[a]! + dp[s-a]!
        best := some (min candidate (best.getD candidate))
    dp := dp.push (best.getD 0)
  return dp.back!

def validCode (w : ℕ → ℕ) (xs : List ℕ) (opt : ℕ) : Option (Tree ℕ) → Bool
  | none => xs.isEmpty
  | some t =>
      (leaves t).mergeSort == xs.mergeSort && cost w t == opt &&
      codeCost w (paths t) == opt && (paths t).all fun p => decode t p.2 == some p.1

def checkQueues (w : ℕ → ℕ) (xs : List ℕ) (opt : ℕ) : IO Unit := do
  let stream := xs.mergeSort fun a b => decide (w a < w b ∨ w a = w b ∧ a ≤ b)
  let z := sorted w stream
  let y := encode w xs
  let n := xs.length
  let d := Nat.clog 2 n
  unless validCode w xs opt z.value && validCode w xs opt y.value &&
      (order w xs).value == stream && y.cost == (order w xs).cost + z.cost &&
      decide (z.cost ≤ 2*n-5) && decide (y.cost ≤ n*d+1-2^d+(2*n-5)) do
    throw (IO.userError s!"Coding error for weights {xs.map w} with optimum {opt}")
  if let a::l := xs then
    unless cost w (huffman w a l).value == opt do throw (IO.userError "Scan disagrees")

def queueWeights (ws : List ℕ) : IO Unit := do
  let opt := queueOracle ws
  checkQueues id ws opt
  checkQueues (fun i => ws[i]!) (List.range ws.length).reverse opt

def main : IO Unit := do
  for n in [:6] do
    for code in [:4^n] do
      queueWeights ((List.range n).map fun i => (code / 4^i) % 4)
  for ws in [[5,9,12,13,16,45], [1,1,2,3,5,8], [1,4,2,3], [0,0,0,0,1,0], [17,5,3,2,1,1,2]] do
    queueWeights ws
  for n in [:34] do
    let stream := (List.range n).map fun i => (2 : ℕ)^(i-1)
    unless (sorted id stream).cost == 2*n-5 do throw (IO.userError s!"Bound missed at {n}")
  IO.println "Two-queue best codes and comparison checks passed"
