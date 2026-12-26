module
public import AlgorithmAnalysis.Profile.Optimization.Square
public meta import AlgorithmAnalysis.Profile.Optimization.Square
public import AlgorithmAnalysis.Profile.Optimization.Optimize
public meta import AlgorithmAnalysis.Profile.Optimization.Optimize

@[expose] public section
open AlgorithmAnalysis.Profile AlgorithmAnalysis.Profile.Square

def points (mask : ℕ) : List Point :=
  ((List.range 9).filter mask.testBit).map fun j => pt (j / 3) (j % 3)

def chainMasks : List (ℕ × ℕ) :=
  (List.range 512).filterMap fun mask =>
    let l := points mask
    if mask ≠ 0 ∧ l.Pairwise (· ≤ ·) then some (mask, fee (rates grid l) grid) else none

def minParts (chains : List ℕ) : ℕ := Id.run do
  let mut dp := #[0]
  for m in [1:512] do
    let mut best := 10
    for c in chains do
      if m &&& c == c then best := min best (1 + dp[m-c]!)
    dp := dp.push best
  return dp[511]!

def maxClique (chains : List ℕ) : ℕ :=
  let good := chains.filter fun m => (points m).length == 2
  (List.range 512).foldl (fun best m =>
    if good.all (fun c => m &&& c != c) then max best (points m).length else best) 0

def main : IO Unit := do
  let costs := chainMasks
  let full := costs.filter fun q => (points q.1).length == 5
  let least := full.foldl (fun opt q => min opt q.2) 100
  unless least == 8 do throw (IO.userError "symmetric lower bound")
  for r in [3:9] do
    let good := costs.filterMap fun (m, f) => if f ≤ r then some m else none
    let expected := if r < 4 then 10 else if r == 4 then 5 else if r == 5 then 4 else 3
    unless minParts good == expected && (r < 4 || maxClique good == expected) do
      throw (IO.userError s!"square budget {r}")
    let z := Partition.count grid r
    unless z.value == (if expected == 10 then none else some expected) do
      throw (IO.userError s!"optimal test count at {r}")
    for k in [:7] do
      let decision := Partition.solve grid r k
      unless decision.value.isSome == decide (expected ≤ k) do
        throw (IO.userError s!"decision for {k} at {r}")
      if let some family := decision.value then
        let chains := List.ofFn family
        let check := chains.all (fun l => decide (l.Pairwise (· ≤ ·)) &&
          decide (fee (rates grid l) grid ≤ r))
        unless check && decide (chains.flatten.Perm (points 511)) do
          throw (IO.userError s!"witness for {k} at {r}")
  for k in [:7] do
    let z := Partition.ceiling grid k
    let expected := if k < 3 then none else if k == 3 then some 6 else if k == 4 then some 5 else some 4
    unless z.value == expected && z.cost .calls ≤ 4 do
      throw (IO.userError s!"minimum ceiling for {k}")
  for d in [:3] do
    let emptyBox := fun _ : Fin d => 0
    unless (Partition.count emptyBox 0).value == some 1 &&
        (Partition.ceiling emptyBox 1).value == some 0 &&
        (Partition.ceiling emptyBox 0).value.isNone do
      throw (IO.userError s!"origin-only box in dimension {d}")
  IO.println "Square chain partitions, incompatibility cliques and exact optimization passed"
