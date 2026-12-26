module
public import AlgorithmAnalysis.Sequences.Coding.Huffman
public meta import AlgorithmAnalysis.Sequences.Coding.Huffman

@[expose] public section
open AlgorithmAnalysis.Huffman

/-- Optimize over bipartitions of every subset of the symbol positions. -/
def codeOracle (ws : List ℕ) : ℕ := Id.run do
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

def checkCode (w : ℕ → ℕ) (x : ℕ) (xs : List ℕ) (opt : ℕ) : IO Unit := do
  let z := huffman w x xs
  let code := paths z.value
  let extended := code.map fun p => (p.1, false::p.2)
  unless codeCost w extended == opt + ((x::xs).map w).sum do
    throw (IO.userError "Cost of incomplete code")
  unless z.cost == xs.length^2 && cost w z.value == opt &&
      ((code.map Prod.fst).mergeSort == (x::xs).mergeSort) &&
      (code.map (fun p => w p.1 * p.2.length)).sum == opt &&
      (code.map Prod.snd).eraseDups.length == code.length do
    throw (IO.userError s!"Huffman for {(x::xs).map w}, expected {opt}, got {cost w z.value}")
  for (a,bits) in code do
    let charged := measuredDecode z.value bits
    let tooLong := measuredDecode z.value (bits ++ [false,true])
    unless charged.value == some a && charged.cost == bits.length &&
        tooLong.value.isNone && tooLong.cost == bits.length do
      throw (IO.userError s!"Branch decisions for {bits}")
    for (_,other) in code do
      if bits.length < other.length && bits.isPrefixOf other then
        throw (IO.userError s!"Prefix collision {bits} {other}")
    unless decode z.value bits == some a && (decode z.value (bits ++ [true])).isNone &&
        (decode z.value (bits ++ [false])).isNone do
      throw (IO.userError s!"Invalid path {bits}")

def checkWeights (ws : List ℕ) : IO Unit := do
  let x::xs := ws | return
  let opt := codeOracle ws
  checkCode id x xs opt
  checkCode (fun i => ws[i]!) 0 (List.range' 1 xs.length) opt

def main : IO Unit := do
  for n in [1:6] do
    for code in [:4^n] do
      checkWeights ((List.range n).map fun i => (code / 4^i) % 4)
  for ws in [[5,9,12,13,16,45], [1,1,2,3,5,8], [1,4,2,3], [0,0,0,0,1,0], [17,5,3,2,1,1,2]] do
    checkWeights ws
  IO.println "Huffman paths, weights and comparisons passed"
