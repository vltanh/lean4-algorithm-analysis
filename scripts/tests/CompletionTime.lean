module
public import AlgorithmAnalysis.Advanced.PlateExpectation
public meta import AlgorithmAnalysis.Advanced.PlateExpectation

@[expose] public section
open AlgorithmAnalysis Plates

def counts (xs : List ℕ) : State := ⟨xs.count 1,xs.count 2,xs.count 3⟩

def draw (xs : List ℕ) (i : ℕ) := xs.modify i (· - 1)

/-- Explicit plate indices keep empty outcomes in the enumeration. -/
def left : ℕ → List ℕ → ℕ
  | 0,xs => if xs.sum = 0 then 0 else 1
  | t+1,xs => ((List.range xs.length).map (fun i => left t (draw xs i))).sum

def main : IO Unit := do
  for n in List.range 6 do
    let v := table n
    let read := fun (s : State) => v.value s.three s.two s.one
    unless v.cost == (n+3).choose 3 do
      throw (IO.userError s!"state count {n}")
    for xs in (List.replicate n (List.range 4)).sections do
      let s := counts xs
      let after := (List.range n).map fun i => read (counts (draw xs i))
      let rhs := if xs.sum = 0 then 0 else (n : ℚ) + after.sum
      unless (n : ℚ)*read s == rhs && (read s == 0) == (xs.sum == 0) do
        throw (IO.userError s!"plate draws {xs}")
      if n ≤ 4 then
        for t in List.range 5 do
          unless unfinished n s t == left t xs && (draws n s t).length == n^t do
            throw (IO.userError s!"unfinished {xs} {t}")
