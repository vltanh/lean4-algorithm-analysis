module
public import AlgorithmAnalysis.Arithmetic.Gaussian
public import AlgorithmAnalysis.Arithmetic.MatrixPower
public import AlgorithmAnalysis.Arithmetic.SpanningTrees
public meta import AlgorithmAnalysis.Arithmetic.Gaussian
public meta import AlgorithmAnalysis.Arithmetic.MatrixPower
public meta import AlgorithmAnalysis.Arithmetic.SpanningTrees

/-! # Linear systems, walks and trees -/
@[expose] public section
namespace LinearSystems
open AlgorithmAnalysis

/- The first row leaves the first column free until the pivot search
reaches the next row. The last column remains free after elimination. -/
def rows : Gaussian.System ℚ 3 := [⟨![0,1,1],4⟩, ⟨![1,1,0],5⟩]
def family := Gaussian.eliminate rows
#guard family.cost == 12
#guard (family.value.map fun f => List.ofFn f.free) == some [false,false,true]
#guard (family.value.map fun f => List.ofFn (f.assign 0).value) == some [1,4,0]
#guard (family.value.map fun f => List.ofFn (f.assign ![0,0,2]).value) == some [3,2,2]
#guard (Gaussian.eliminate (⟨![0,1,1],5⟩ :: rows)).value.isNone

example (f : Gaussian.Family ℚ 3) (h : family.value = some f) (u : Fin 3 → ℚ) :
    Gaussian.Solves rows (f.assign u).value :=
  ((Gaussian.solutions (rows := rows) h _ _).mp rfl).1

/- An entry counts walks from its row to its column, with multiplicities. -/
def arcs : MatrixPower.Square ℕ 2 := Matrix.of ![![0,2],![1,1]]
#guard (MatrixPower.power arcs 0).value 0 0 == 1
#guard (MatrixPower.power arcs 3).value 0 1 == 6
#guard (MatrixPower.power arcs 3).cost == 16

/- The initial window is in chronological order. -/
def fib := MatrixPower.term (fun _ : Fin 2 => 1) (fun i => i.val) 40
#guard fib.value == 102334155 && fib.cost == 50

/- A root and four nonroot vertices form the complete graph on five vertices. -/
#guard (SpanningTrees.count ℤ (⊤ : SpanningTrees.Graph 4)).value == 125
#guard (SpanningTrees.count ℤ (⊥ : SpanningTrees.Graph 4)).value == 0
#guard (SpanningTrees.count ℤ (⊥ : SpanningTrees.Graph 0)).value == 1

/- Choosing a loop never helps to reach the root. The other choices
have total weight 2·3 + 2·5 + 7·3. -/
def weights : MatrixTree.Weight ℤ 2 :=
  fun i p => match p with
    | none => if i = 0 then 2 else 3
    | some j => if i = j then 99 else if i = 0 then 7 else 5
/- Removing the root from the weighted Laplacian cancels the loops. -/
def minor : BirdDeterminant.Square ℤ 2 := Matrix.of ![![9,-7],![-5,8]]
#guard (BirdDeterminant.determinant minor).value == 37
#guard (BirdDeterminant.determinant minor).cost == 6
#guard (MatrixTree.count weights).value == 37
#guard (MatrixTree.count weights).cost == 6

end LinearSystems
