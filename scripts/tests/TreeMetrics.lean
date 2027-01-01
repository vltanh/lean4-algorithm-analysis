module
public import AlgorithmAnalysis.DataStructures.TreeMetrics
public meta import AlgorithmAnalysis.DataStructures.TreeMetrics

@[expose] public section
open AlgorithmAnalysis.SearchTree AlgorithmAnalysis.TreeMetrics

def shapes : ℕ → List (Tree Unit)
  | 0 => [.empty]
  | h+1 => let ts := shapes h
           .empty :: ts.flatMap (fun l => ts.map (fun r => .node l () r))

def paths : Tree Unit → List (List Bool)
  | .empty => []
  | .node l _ r => [] :: (paths l).map (false :: ·) ++ (paths r).map (true :: ·)

def reference (t : Tree Unit) :=
  let ps := paths t
  let lengths := ps.flatMap fun a => ps.map fun b =>
    let shared := ((a.zip b).takeWhile fun (i,j) => i == j).length
    a.length + b.length - 2 * shared
  (lengths.max?).getD 0

def check (t : Tree Unit) : IO Unit := do
  let fast := measure t
  let slow := rescan t
  let ps := paths t
  let n := ps.length
  let pairs := (ps.map fun p => p.length + 1).sum
  let depth := ((ps.map fun p => p.length + 1).max?).getD 0
  unless fast.value.span == reference t && fast.value.depth == depth &&
      fast.cost == n && slow.value == fast.value.span && slow.cost == pairs &&
      pairs + separated t == n * (n+1) / 2 do
    throw (IO.userError s!"tree paths {ps}")

def main : IO Unit := do
  for t in shapes 4 do check t
  for n in [:35] do
    let t := spine () n
    check t
    unless (measure t).value.balanced == (n ≤ 2) &&
        (rescan t).cost == n * (n+1) / 2 do
      throw (IO.userError s!"spine {n}")
