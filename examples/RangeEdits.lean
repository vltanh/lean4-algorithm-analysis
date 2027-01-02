module
public import AlgorithmAnalysis.DataStructures.Beats
public import AlgorithmAnalysis.DataStructures.ImplicitTreap
public import AlgorithmAnalysis.DataStructures.SquareBlocks
public meta import AlgorithmAnalysis.DataStructures.Beats
public meta import AlgorithmAnalysis.DataStructures.ImplicitTreap
public meta import AlgorithmAnalysis.DataStructures.SquareBlocks

/-! # Aggregates under changes of value and order -/
@[expose] public section
namespace RangeEdits
open AlgorithmAnalysis

/- The tail of the array has no cached sum. -/
def blocks := SquareBlocks.build 3 #[1,-2,3,4,5,6,-7,8]
def inBlock := SquareBlocks.add 3 blocks.value 2 7
def tail := SquareBlocks.add 3 inBlock.value 6 3
#guard blocks.cost == 6
#guard blocks.value.sums == #[2,15]
#guard inBlock.cost == 2
#guard tail.cost == 1
#eval SquareBlocks.query 3 tail.value 1 8
#guard (SquareBlocks.query 3 tail.value 1 8).value == 27
#guard (SquareBlocks.query 3 tail.value 1 8).cost == 5

/- Reversal changes the positions used by the next cut. -/
def seq := ImplicitTreap.build [(2,1),(4,-2),(1,3),(3,4),(4,5)]
def a := ImplicitTreap.reverseRange seq.value 1 5
def b := ImplicitTreap.reverseRange a.value 0 3
#eval ImplicitTreap.values b.value
#guard ImplicitTreap.values b.value == [4,5,1,3,-2]
#guard (ImplicitTreap.rangeSum b.value 2 5).value == 2
#guard (ImplicitTreap.build (ImplicitTreap.ascending 0 8)).cost == 28

/- A cap strictly between the two largest keys stays at the root. A cap
equal to the second largest key must combine their multiplicities. -/
def bars := #[1,9,9,2,4,3,9,5]
def tree := Beats.build (fun i => bars[i]!) 3 0
def above := Beats.run 6 3 tree.value 0 8
def tie := Beats.run 5 3 above.value.1 0 8
#guard tree.cost == 7
#guard above.value.2 == 42 && above.cost == 0
#guard tie.value.2 == 33 && tie.cost > 0
#guard (Beats.info tie.value.1).times == 4
#guard (Beats.rangeSum 3 tie.value.1 2 6).value == 14
def results := Beats.batch 3 tree.value [⟨6,0,8⟩,⟨5,0,8⟩,⟨0,2,6⟩]
#eval results.value.2
#guard results.value.2 == [42,33,14]
#guard (Beats.rangeSum 3 results.value.1 0 8).value == 16

end RangeEdits
