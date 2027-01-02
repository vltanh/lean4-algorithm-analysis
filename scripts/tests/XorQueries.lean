module
public import AlgorithmAnalysis.Arithmetic.XorBasis
public import AlgorithmAnalysis.Advanced.XorSubarray
public meta import AlgorithmAnalysis.Arithmetic.XorBasis
public meta import AlgorithmAnalysis.Advanced.XorSubarray

@[expose] public section
open AlgorithmAnalysis

def brute (xs : List ℕ) : ℕ := Id.run do
  let mut best := 0
  for i in [:xs.length] do
    let mut value := 0
    for x in xs.drop i do
      value := value ^^^ x
      best := max best value
  return best

def checkWords (w start : ℕ) (tail : List ℕ) : IO Unit := do
  let xs := start :: tail
  let basis := XorBasis.build w xs
  let trie := XorTrie.build w start tail
  let options := (xs.sublists.map fun l => l.foldl (· ^^^ ·) 0).eraseDups
  let subarray := XorSubarray.maximum w xs
  unless basis.cost ≤ xs.length*w && trie.cost == xs.length*w &&
      subarray.cost == w+xs.length*(1+2*w) && subarray.value == brute xs &&
      (XorBasis.distinct w xs).value == options.length do
    throw (IO.userError s!"XOR table on {xs}")
  for x in [:2^w+1] do
    let hit := XorBasis.contains basis.value x
    let subset := XorBasis.maximize basis.value x
    let word := XorTrie.query trie.value x
    unless hit.cost == w && subset.cost == w && word.cost == w &&
        hit.value == options.contains x &&
        subset.value == (options.map (x ^^^ ·)).foldl max 0 &&
        word.value == (xs.map (x ^^^ ·)).foldl max 0 do
      throw (IO.userError s!"XOR query {x} on {xs}")

def main : IO Unit := do
  for w in [:4] do
    for a in [:2^w] do
      for b in [:2^w] do
        for c in [:2^w] do
          checkWords w a [b,c]
  for k in [:64] do
    checkWords 5 (k%32) ((List.range 6).map fun i => (k*(i+1)+i*i)%32)
