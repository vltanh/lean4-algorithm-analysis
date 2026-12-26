module
public import AlgorithmAnalysis.DynamicProgramming.MatrixChain
public meta import AlgorithmAnalysis.DynamicProgramming.MatrixChain

@[expose] public section
open AlgorithmAnalysis.MatrixChain

structure ProductShape where
  rows : ℕ
  cols : ℕ
  plan : Plan

def initial : ℕ → List ℕ → List ProductShape
  | i, a::b::tail => ⟨a,b,⟨.leaf i,0⟩⟩ :: initial (i+1) (b::tail)
  | _, _ => []

/-- Contract any adjacent pair in the current list of matrices. -/
def contractions : List ProductShape → List (List ProductShape)
  | x::y::xs =>
    let cost := x.plan.work + y.plan.work + x.rows*x.cols*y.cols
    let z := ⟨x.rows,y.cols,⟨.join x.plan.tree y.plan.tree,cost⟩⟩
    (z::xs) :: (contractions (y::xs)).map (x :: ·)
  | _ => []

def finish : ℕ → List ProductShape → List Plan
  | _, [x] => [x.plan]
  | 0, _ => []
  | k+1, xs => (contractions xs).flatMap (finish k)

def inputs : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (inputs n).flatMap fun xs => [0::xs, 1::xs, 3::xs]

def check (dims : List ℕ) : IO Unit := do
  let n := dims.length - 1
  let plans := finish n (initial 0 dims)
  let result := optimize dims
  unless result.value.map Plan.work == (plans.map Plan.work).min? do
    throw (IO.userError s!"minimum work on {dims} gave {repr result}")
  if let some p := result.value then
    unless plans.contains p do throw (IO.userError s!"illegal tree or count on {dims}")
  unless result.cost == (n^3-n)/6 do throw (IO.userError s!"trial count on {dims}")

def main : IO Unit := do
  for k in [:8] do
    for dims in inputs k do check dims
  check [30,35,15,5,10,20,25]
  check [9,7,5,3,5,7,9,11]
  IO.println "Matrix-chain split trials, optimal scalar counts and tree checks passed"
