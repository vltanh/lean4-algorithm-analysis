module
public import AlgorithmAnalysis.DynamicProgramming.Domino
public import AlgorithmAnalysis.DynamicProgramming.Elevator
public import AlgorithmAnalysis.DynamicProgramming.HamiltonianPaths
public import AlgorithmAnalysis.DynamicProgramming.PerfectMatching
public meta import AlgorithmAnalysis.DynamicProgramming.Domino
public meta import AlgorithmAnalysis.DynamicProgramming.Elevator
public meta import AlgorithmAnalysis.DynamicProgramming.HamiltonianPaths
public meta import AlgorithmAnalysis.DynamicProgramming.PerfectMatching

@[expose] public section
open AlgorithmAnalysis

def checkAssignments (n : ℕ) : IO Unit := do
  let indices := List.finRange n
  for bits in List.range (2^(n*n)) do
    let a : PerfectMatching.Matrix n := fun x y => bits.testBit (x.val*n + y.val)
    let count := (indices.permutations.filter fun xs =>
      (indices.zip xs).all fun (i,j) => a i j).length
    let z := PerfectMatching.count a
    unless z.value == count && z.cost == n * 2^(n-1) do
      throw (IO.userError s!"assignment matrix {n} {bits}")

def checkRoutes (n : ℕ) : IO Unit := do
  let vertices := List.finRange (n+1)
  for seed in List.range 5 do
    let arc : HamiltonianPaths.Arcs n := fun u v =>
      (u.val * (seed+3) + (seed+v.val)*(v.val+1)) % (seed+2)
    for s in vertices do
      for t in vertices do
        let ways := vertices.permutations.filter fun p => p.head? == some s && p.getLast? == some t
        let want := (ways.map fun p =>
          ((p.zip p.tail).map fun (i,j) => arc i j).prod).sum
        let z := HamiltonianPaths.count arc s t
        unless z.value == want && z.cost == (n+1)*(n*2^(n-1)) do
          throw (IO.userError s!"path multiplicity {seed} {s} {t}")

/-- Insert each person into any existing group or start a new one. -/
def arrangements : List ℕ → List (List ℕ)
  | [] => [[]]
  | w::ws => (arrangements ws).flatMap fun loads =>
      (w::loads) :: ((List.range loads.length).map fun i => loads.modify i (· + w))

def checkPacking (n : ℕ) : IO Unit := do
  for weights in (List.replicate n [0,1,2,3]).sections do
    let choices := arrangements weights
    for cap in List.range 5 do
      let feasible := choices.filter fun loads => loads.all (· ≤ cap)
      let minimum := (feasible.map List.length).min?
      let z := Elevator.solve (n:=n) cap (fun i => weights[i.val]!)
      unless z.value.map (·.rides) == minimum && z.cost == n*2^(n-1) do
        throw (IO.userError s!"rides {weights} {cap}")
      if let some p := z.value then
        let order := p.order.map Fin.val
        unless order.mergeSort == List.range n do
          throw (IO.userError s!"passenger order {order}")
        let greedy := Capacity.pack cap (order.map (fun i => weights[i]!))
        unless greedy.value == some (p.rides,p.load) do
          throw (IO.userError s!"ride loads {weights} {cap}")

/-- Try every second cell in the unused list, using coordinates to
check adjacency independently of the profile representation. -/
def placements : ℕ → List (ℕ × ℕ) → ℕ
  | _,[] => 1
  | 0,_::_ => 0
  | k+1,(i,j)::xs =>
    (xs.map fun q =>
      if (q.1 = i+1 ∧ q.2 = j) ∨ (q.1 = i ∧ q.2 = j+1)
      then placements k (xs.erase q) else 0).sum

def checkBoards : IO Unit := do
  for h in List.range 6 do
    for w in List.range 6 do
      let cells := (List.range h).product (List.range w)
      let z := Domino.count h w
      unless z.value == placements (h*w) cells && z.value == (Domino.count w h).value &&
          z.cost == h*w*2^w do
        throw (IO.userError s!"domino placements {h} {w}")

def main : IO Unit := do
  checkBoards
  for n in List.range 4 do checkAssignments n
  for n in List.range 5 do checkRoutes n
  for n in List.range 6 do checkPacking n
