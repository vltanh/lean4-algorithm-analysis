module
public import AlgorithmAnalysis.Advanced.Knuth
public import AlgorithmAnalysis.DynamicProgramming.AdjacentMerge
public import AlgorithmAnalysis.DynamicProgramming.SquarePartition
public meta import AlgorithmAnalysis.Advanced.Knuth
public meta import AlgorithmAnalysis.DynamicProgramming.AdjacentMerge
public meta import AlgorithmAnalysis.DynamicProgramming.SquarePartition

@[expose] public section
open AlgorithmAnalysis

def checkRows : IO Unit := do
  for n in List.range 11 do
    for m in List.range 8 do
      let upper := n+m*Fenwick.bits n
      unless (MonotoneRows.solve (MonotoneRows.falling m) n m).cost == upper do
        throw (IO.userError s!"row search maximum {n} {m}")
      for offset in List.range 4 do
        let a := fun (i j : ℕ) => ((2:ℤ)*j-3*i+offset)^2 + j%3
        let z := MonotoneRows.solve a n m
        let want := (List.range n).map fun i =>
          (List.range (m+1)).foldl (fun (v : ℕ × ℤ) j =>
            if a i j < v.2 then (j,a i j) else v) (0,a i 0)
        unless z.value == want && z.cost ≤ upper do
          throw (IO.userError s!"row minima {n} {m} {offset}")

/-- At each gap, either extend the first block or begin a block. -/
def sums : List ℕ → List (List ℕ)
  | [] => [[]]
  | x::xs => (sums xs).flatMap fun
    | [] => [[x]]
    | y::ys => [x::y::ys,(x+y)::ys]

def checkSquares : IO Unit := do
  for n in List.range 7 do
    for xs in (List.replicate n [0,1,4]).sections do
      let options := sums xs
      for k in List.range (n+2) do
        let costs := (options.filter (·.length == k)).map fun parts =>
          (parts.map (·^2)).sum
        let z := SquarePartition.solve xs k
        unless z.value == costs.min? && z.cost ≤ SquarePartition.budget (n-k) (k-1) do
          throw (IO.userError s!"square partition {xs} {k}")

/-- Try every adjacent pair, tracking the current pile sizes directly. -/
def moves : ℕ → List ℕ → List ℕ
  | 0,_ => [0]
  | n+1,xs =>
    (List.range (xs.length-1)).flatMap fun i =>
      let total := xs[i]!+xs[i+1]!
      let next := xs.take i ++ total :: xs.drop (i+2)
      (moves n next).map (total + ·)

def checkMerges : IO Unit := do
  for n in List.range 7 do
    for xs in (List.replicate n [0,1,5]).sections do
      let z := AdjacentMerge.solve xs
      let d := n-1
      unless some z.value == (moves d xs).min? && 2*z.cost + 3*d ≤ 3*d*d+2 do
        throw (IO.userError s!"neighboring piles {xs}")

def checkBands : IO Unit := do
  for n in List.range 7 do
    for u in List.range 8 do
      let p := fun (i : ℕ) => (i+u)/3
      let w : KnuthTable.Weight ℕ := fun i j => (p j-p i)^2
      let table := KnuthTable.fill w n n
      for i in List.range (n+1) do
        for j in List.range' i (n+1-i) do
          unless KnuthTable.get table.value i j == KnuthTable.optimum w i j do
            throw (IO.userError s!"split table {i} {j} {u}")
      unless 2*table.cost + 3*n ≤ 3*n*n+2 do
        throw (IO.userError s!"split trials {n} {u}")
      let searches := Knuth.solve (fun i => (p i : ℚ)/7) n
      unless searches.value == (Knuth.build (fun i => (p i : ℚ)/7) 0 n).swap do
        throw (IO.userError s!"search tree {n} {u}")

def main : IO Unit := do
  checkBands
  checkMerges
  checkRows
  checkSquares
