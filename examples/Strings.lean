module
public import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public import AlgorithmAnalysis.DynamicProgramming.Palindrome
public import AlgorithmAnalysis.Sequences.Manacher
public import AlgorithmAnalysis.Sequences.PalindromeIndex
public import AlgorithmAnalysis.Sequences.PalindromicTree
public meta import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public meta import AlgorithmAnalysis.DynamicProgramming.Palindrome
public meta import AlgorithmAnalysis.Sequences.Manacher
public meta import AlgorithmAnalysis.Sequences.PalindromeIndex
public meta import AlgorithmAnalysis.Sequences.PalindromicTree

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

/- Among equal longest palindromic substrings the leftmost wins.
A run of equal symbols gives different radii at gaps and at symbols. -/
#guard (Manacher.longest (#[] : Array ℕ)).value.length == 0
#guard (Manacher.longest #[1,1]).cost == 1
#guard (Manacher.longest #[1,2,1,2]).value.start == 0
#guard (Manacher.longest #[1,2,1,2]).value.length == 3
#guard (Manacher.longest #[8,1,2,2,1,6]).value.start == 1
#guard (Manacher.longest #[8,1,2,2,1,6]).value.length == 4
#guard (Manacher.both #[1,1,1,1]).value == (#[0,1,2,1],#[0,1,1,0])
#guard (Manacher.longest (Manacher.witness 100)).cost == 390

theorem extremal_word (n : ℕ) (hn : 4 ≤ n) :
    (Manacher.longest (Manacher.witness n)).cost = 4*n-10 := by
  rw [(Manacher.sharp (α := ℕ) n).2.2, Manacher.worst_eq, ite_eq_right (Nat.not_lt.mpr hn)]

/- Test the middle of the text before and after a replacement.
The original index is still available for independent queries. -/
def digits : List (Fin 3) := [0,1,2,1,1,0]
def index := (PalindromeIndex.build digits).value
def edited := PalindromeIndex.replace index 3 (2 : Fin 3)
#guard !(PalindromeIndex.query index 1 5).value
#guard (PalindromeIndex.query edited.value 1 5).value
#guard edited.cost == 3
#guard (PalindromeIndex.query edited.value 0 9).value

example (i j : ℕ) :
    let u := ((digits.set 3 2).take j).drop i
    (PalindromeIndex.query edited.value i j).value = true ↔ u = u.reverse :=
  (PalindromeIndex.query_spec
    (PalindromeIndex.replace_spec (PalindromeIndex.build_spec digits).1 3 2).1 i j).1

/- In ababa, the palindrome aba appears at both ends. Its node
records the first exclusive end position and links to a. -/
def tree := (PalindromicTree.build "ababa".toList).value
#guard (tree.nodes.lookup "aba".toList).map (·.firstEnd) == some 3
#guard PalindromicTree.link tree.nodes "aba".toList == ['a']
#guard tree.longest == "ababa".toList
#guard tree.nodes.length == 5

example (w : List Char) (u : List Char) :
    u ∈ PalindromicTree.names (PalindromicTree.build w).value.nodes ↔
    u ≠ [] ∧ u.reverse = u ∧ u <:+: w :=
  (PalindromicTree.nodes_spec w).2.1 u

#guard (PalindromicTree.lengths "ababa".toList).value == [1,1,3,3,5]
#guard (PalindromicTree.lengths "abba".toList).value == [1,1,2,4]

end Strings
