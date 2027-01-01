module
public import AlgorithmAnalysis.DataStructures.SparseTable
public meta import AlgorithmAnalysis.DataStructures.SparseTable

@[expose] public section
open AlgorithmAnalysis.SparseTable

def first (x _ : ℕ) := x
instance : Std.Associative first := ⟨fun _ _ _ => rfl⟩
instance : Std.IdempotentOp first := ⟨fun _ => rfl⟩

def main : IO Unit := do
  for n in [:66] do
    let xs := (List.range n).map fun i => ((i+1)*(73-i) + n) % 13
    let a := build min xs.toArray
    let b := build max xs.toArray
    let c := build first xs.toArray
    let h := Nat.log 2 n
    let stored := (a.value.rows.toList.map Array.size).sum
    unless a.cost + 2^(h+1) == h*(n+1)+2 && stored == n+a.cost do
      throw (IO.userError s!"construction {n}")
    for l in [:n+3] do
      for r in [:n+3] do
        let sub := (xs.take r).drop l
        let answer := a.value.query l r
        unless answer.value == sub.min? && (b.value.query l r).value == sub.max? &&
            (c.value.query l r).value == sub.head? &&
            answer.cost == (if sub.isEmpty then 0 else 1) do
          throw (IO.userError s!"sparse query {n} {l} {r}")
