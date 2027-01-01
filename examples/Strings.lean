module
public import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public import AlgorithmAnalysis.DynamicProgramming.Palindrome
public meta import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public meta import AlgorithmAnalysis.DynamicProgramming.Palindrome

/-! # Which characters must stay together? -/
@[expose] public section
namespace Strings
open AlgorithmAnalysis

def left := "ABCD".toList
def right := "ABxCD".toList

#eval (Grid.lcs left right).map String.ofList
#eval (CommonSubstring.solve left right).map String.ofList
#guard (Grid.lcs left right).value == left
#guard (CommonSubstring.solve left right).value.length == 2
#guard (Grid.lcs left right).cost == 20
#guard (CommonSubstring.solve left right).cost == 20

/-- Every common block is eligible in the problem that permits gaps. -/
theorem length_bound {α : Type} [DecidableEq α] (xs ys : List α) :
    (CommonSubstring.solve xs ys).value.length ≤ (Grid.lcs xs ys).value.length := by
  have block := (CommonSubstring.solve_spec xs ys).2
  exact (Grid.lcs_spec xs ys).2.2.2 _ block.1.sublist block.2.1.sublist

/- To make a palindrome, choose whether to insert or to delete.
The same interval computation returns witnesses for both tasks. -/
open Palindrome
def word := "race".toList
def answer := solve word

#eval (String.ofList (text answer.value.short), String.ofList (text answer.value.long),
  answer.value.edits, answer.cost)
#guard answer.value.edits == 3 && answer.cost == 6

theorem symmetric_lengths (xs : List Char) :
    let a := (solve xs).value
    (text a.short).length + (text a.long).length = 2 * xs.length := by
  have ok := (solve_spec xs).2
  dsimp only
  rw [ok.inserted]
  have := ok.deleted
  omega

end Strings
