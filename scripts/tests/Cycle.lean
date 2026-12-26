module
public import AlgorithmAnalysis.Graphs.Traversal.Cycle
public meta import AlgorithmAnalysis.Graphs.Traversal.Cycle

@[expose] public section
open AlgorithmAnalysis.Cycle Function

def visit {n : ℕ} (f : Fin n → Fin n) (x : Fin n) : Option (ℕ × ℕ × Fin n) := Id.run do
  let mut seen : List (Fin n) := []
  let mut i := x
  for _ in [:n+1] do
    if seen.contains i then
      let m := seen.idxOf i
      return some (m, seen.length - m, i)
    seen := seen ++ [i]
    i := f i
  return none

def checkCycle {n : ℕ} (f : Fin n → Fin n) (x : Fin n) : IO ℕ := do
  let some (m,t,entry) := visit f x | throw (IO.userError "Missing repeat")
  let some k := (List.range' 1 n).find? (fun j => f^[j] x == f^[j+j] x)
    | throw (IO.userError "Missing meeting")
  let z := floyd f x
  for r in [z, detect f (m+t) x, detect f (n+1) x] do
    unless r.value.stem == m && r.value.period == t && r.value.meeting == k &&
        r.value.entry == entry && r.cost == 3*k + 2*m + t do
      throw (IO.userError s!"Cycle at {x} in {(List.finRange n).map f} gave {repr r.value} with cost {r.cost}")
  return z.cost

def main : IO Unit := do
  for a in [:5] do
    let n := a+1
    let mut worst := 0
    for code in [:n^n] do
      let f : Fin n → Fin n := fun x => ⟨(code / n^x.val) % n, Nat.mod_lt _ (by omega)⟩
      for x in List.finRange n do
        worst := max worst (← checkCycle f x)
    unless worst == max (4*n) (5*n-4) do throw (IO.userError s!"Maximum at size {n}")
  for n in [6,7,15,31,63] do
    for entry in List.finRange (n+1) do
      let _ ← checkCycle (lasso entry) 0
  IO.println "Successor map cycle checks passed"
