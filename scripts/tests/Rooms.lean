module
public import AlgorithmAnalysis.DynamicProgramming.Rooms
public meta import AlgorithmAnalysis.DynamicProgramming.Rooms

@[expose] public section
open AlgorithmAnalysis
abbrev Job := Nat × Nat

def free : List Job → Bool
  | [] | [_] => true
  | a :: b :: xs => a.2 ≤ b.1 && free (b :: xs)

def checkRooms (jobs : List Job) : IO Unit := do
  let rooms := Rooms.schedule Prod.fst Prod.snd jobs
  let n := jobs.length
  let events := jobs.flatMap fun (a,b) => [(a,1), (b,0)]
  let mut here := 0
  let mut peak := 0
  let before (x y : Job) := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))
  for (_,e) in events.mergeSort before do
    if e == 0 then here := here - 1 else here := here + 1
    peak := max peak here
  unless rooms.value.length == peak && rooms.value.all free &&
      rooms.value.flatten.mergeSort before == jobs.mergeSort before && rooms.cost ≤ n.choose 2 do
    throw (IO.userError s!"rooms {jobs} {rooms.value}")

def main : IO Unit := do
  let types : Array Job := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  for n in [:6] do
    for code in [:types.size^n] do
      checkRooms ((List.range n).map fun i => types[(code / types.size^i) % types.size]!)
  for n in [:30] do
    let all := List.replicate n (1,4)
    checkRooms all
    unless (Rooms.schedule Prod.fst Prod.snd all).cost == n.choose 2 do
      throw (IO.userError "full overlap")
