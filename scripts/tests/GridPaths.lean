module
public import AlgorithmAnalysis.DynamicProgramming.GridPaths
public meta import AlgorithmAnalysis.DynamicProgramming.GridPaths

@[expose] public section
open AlgorithmAnalysis.GridPaths

def check (m n mask : Nat) : IO Unit := do
  let weight := fun i j => if mask.testBit (i*n+j) then none
     else some (Int.ofNat ((i*5 + j*7 + mask) % 11) - 7)
  let ans := solve weight (List.range m) (List.range n)
  let mut candidates : List Route := []
  for code in [:2^(m+n-2)] do
    let steps := (List.range (m+n-2)).map fun i =>
      if code.testBit i then Step.down else Step.right
    let mut row := 0
    let mut col := 0
    let mut score := weight row col
    for step in steps do
      match step with
      | .down => row := row + 1
      | .right => col := col + 1
      score := score.bind (fun a => (weight row col).map (a + ·))
    if row + 1 == m && col + 1 == n then
      if let some v := score then candidates := (steps,v) :: candidates
  let best := (candidates.map Prod.snd).max?
  unless ans.cost == m*n && ans.value.ways == candidates.length &&
      ans.value.best.map Prod.snd == best &&
      (ans.value.best.all (fun p => candidates.contains p)) do
    throw (IO.userError s!"grid {m} {n} {mask} {repr ans.value}")

def main : IO Unit := do
  for m in [:4] do
    for n in [:4] do
      for mask in [:2^(m*n)] do check m n mask
  for mask in [:500] do check 4 5 (mask * 7918)
