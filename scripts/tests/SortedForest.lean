module
public import AlgorithmAnalysis.Graphs.Forests.SortedForest
public meta import AlgorithmAnalysis.Graphs.Forests.SortedForest

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.SortedForest

abbrev Edge (n : ℕ) := Fin n × Fin n × ℤ

def fromEdges {n : ℕ} (l : List (Edge n)) : Forest.Graph n l.length :=
  ⟨fun i => (l.get i).1, fun i => (l.get i).2.1, fun i => (l.get i).2.2⟩

def exampleEdges : List (Edge 5) :=
  [(0,1,-3), (2,2,-8), (0,1,-3), (1,2,-3), (2,3,1), (0,2,-3), (3,3,0), (3,0,1)]

def verify {n : ℕ} (l : List (Edge n)) : IO Unit := do
  let g := fromEdges l
  let m := l.length
  let z := kruskal g
  let sorted := sort g
  let selected := Disjoint.select g (Forest.ordered g) (Disjoint.empty _)
  unless sorted.value == Forest.ordered g && z.value == Forest.kruskal g do
    throw <| IO.userError s!"order {l}"
  unless z.cost .compare == sorted.cost && z.cost .read == selected.cost do
    throw <| IO.userError s!"counters {l}"
  unless z.cost .compare + 2 ^ Nat.clog 2 m ≤ m * Nat.clog 2 m + 1 &&
      z.cost .read ≤ 2 * m * (1 + Nat.log 2 n) do
    throw <| IO.userError s!"budget {l}"
  let w : Work → ℕ := fun i => if i == .compare then 7 else 11
  unless Profile.price w z.cost == 7*sorted.cost + 11*selected.cost do
    throw <| IO.userError s!"price {l}"

def edgeAlphabet : List (Edge 3) := do
  let i ← List.finRange 3
  let j ← List.finRange 3
  let w ← [-1, 1]
  return (i,j,w)

def tests : IO Unit := do
  verify (n := 0) []
  verify (n := 2) []
  verify exampleEdges
  let g := fromEdges exampleEdges
  unless (sort g).value.map Fin.val == [1,0,2,3,5,6,4,7] &&
      (kruskal g).value.map Fin.val == [0,3,4] do
    throw <| IO.userError "hand example"
  for a in edgeAlphabet do
    verify [a]
    for b in edgeAlphabet do
      verify [a,b]
      for c in edgeAlphabet do
        verify [a,b,c]
  IO.println "Multigraph tests passed"

def main : IO Unit := do
  tests
