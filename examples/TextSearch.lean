module
public import AlgorithmAnalysis.Advanced.PrefixOrder
public import AlgorithmAnalysis.Advanced.SuffixTable
public import AlgorithmAnalysis.DataStructures.Trie
public import AlgorithmAnalysis.Sequences.BurrowsWheeler
public import AlgorithmAnalysis.Sequences.Duval
public import AlgorithmAnalysis.Sequences.StringSort
public import AlgorithmAnalysis.Sequences.SuffixAutomaton
public import AlgorithmAnalysis.Sequences.ZAlgorithm
public meta import AlgorithmAnalysis.Advanced.PrefixOrder
public meta import AlgorithmAnalysis.Advanced.SuffixTable
public meta import AlgorithmAnalysis.DataStructures.Trie
public meta import AlgorithmAnalysis.Sequences.BurrowsWheeler
public meta import AlgorithmAnalysis.Sequences.Duval
public meta import AlgorithmAnalysis.Sequences.StringSort
public meta import AlgorithmAnalysis.Sequences.SuffixAutomaton
public meta import AlgorithmAnalysis.Sequences.ZAlgorithm

/-! # Dictionary keys, prefixes and occurrences

UTF-8 bytes can serve as dictionary keys, sort keys or pattern symbols.
Offsets and pattern lengths below count bytes, starting at position zero.
-/
@[expose] public section
namespace TextSearch
open AlgorithmAnalysis Trie

/-- Equal terms keep their order, even when the page numbers are out of order. -/
def index := [("artist", 6), ("art", 9), ("book", 1), ("art", 3)]
def sorted := StringSort.msd (fun entry => bytes entry.1) index

#eval sorted
#guard sorted.value == [("art", 9), ("art", 3), ("artist", 6), ("book", 1)]
#guard sorted.cost == 13

def codes : Tree 256 ℕ :=
  let t := (insert .empty (bytes "car") 17).value
  (insert t (bytes "cart") 31).value

#eval lookup codes (bytes "carton")
#eval (longest codes (bytes "carton")).value.map Prod.snd
#guard (lookup codes (bytes "carton")).value == none
#guard (longest codes (bytes "carton")).value == some (bytes "cart", 31)

def smaller := (erase codes (bytes "cart")).value
#guard (longest smaller (bytes "carton")).value == some (bytes "car", 17)

theorem read_back (t : Tree 256 ℕ) (s : String) (id : ℕ) :
    (lookup (insert t (bytes s) id).value (bytes s)).value = some id := by
  rw [(lookup_spec _ _).1, (insert_spec ..).2, ite_eq_left rfl]

open AlgorithmAnalysis.Substring

def pattern := (bytes "cat").toArray
def text := (bytes "hello world").toArray
#eval (prepare pattern).cost
#eval naive pattern text
#eval boyerMoore pattern text
#guard (prepare pattern).cost == 259
#guard (naive pattern text).cost == 9
#guard (boyerMoore pattern text).cost == 3
#guard (boyerMoore pattern text).value == none
#guard (boyerMoore pattern (bytes "πcat").toArray).value == some 2

/-- The first-occurrence specification leaves no freedom in the result. -/
theorem agree {r : ℕ} (p t : Array (Fin r)) :
    (naive p t).value = (boyerMoore p t).value := by
  have a := (naive_spec p t).2
  have b := (boyerMoore_spec p t).2
  generalize (naive p t).value = i at *
  generalize (boyerMoore p t).value = j at *
  cases i <;> cases j
  · rfl
  · exact (a _ b.1 b.2.1).elim
  · exact (b _ a.1 a.2.1).elim
  · apply congrArg some
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun h => a.2.2 _ b.1 h b.2.1)
      (Nat.le_of_not_gt fun h => b.2.2 _ a.1 h a.2.1)

/- For overlapping occurrences, Z reports starts and KMP reports the
positions immediately after the matches. -/
def p := (bytes "aba").toArray
def t := (bytes "ababa").toArray

#eval ZAlgorithm.build t
#eval ZAlgorithm.occurrences p t
#eval Pattern.kmp p.toList t.toList
#eval ZAlgorithm.periods t
#guard (ZAlgorithm.build t).value == #[0, 0, 3, 0, 1]
#guard (ZAlgorithm.occurrences p t).value == [0, 2]
#guard (Pattern.kmp p.toList t.toList).value == [3, 5]
#guard (ZAlgorithm.periods t).value == [2, 4, 5]

example (i : ℕ) : i ∈ (ZAlgorithm.occurrences p t).value ↔
    i + p.size ∈ (Pattern.kmp p.toList t.toList).value :=
  ZAlgorithm.agrees_kmp p t i

/- Prefix comparisons sometimes follow from the ranks and lengths
alone. Other pairs need the minimum adjacent common prefix. -/
-- Ranks 0, 1, 2 stand for [1,1,1], [1,1,2], [1,2].
def adjacent := (SparseTable.build min (#[2,1] : Array ℕ)).value
#guard (PrefixOrder.common adjacent 0 2).value == 1
#guard (PrefixOrder.compareLE adjacent 0 1 3 2).value == false
#guard (PrefixOrder.compareLE adjacent 0 2 3 2).value == true
#guard (PrefixOrder.compareLE adjacent 2 0 1 3).value == true
#guard (PrefixOrder.compareLE adjacent 2 0 2 3).value == false
#guard (PrefixOrder.compareLE adjacent 0 2 1 2).cost == 0
#guard (PrefixOrder.compareLE adjacent 1 1 2 1).cost == 0

/- Positions 0 and 2 both start with the word [1,2], but the first
suffix is longer. The shorter slice at position 0 sorts first. -/
def suffixes := (SuffixTable.build [1,2,1,2]).value
#guard (SuffixTable.compare suffixes 0 2 1 2).value
#guard !(SuffixTable.compare suffixes 0 2 3 2).value
#guard (SuffixTable.compare suffixes 0 2 1 2).cost == 1
#guard (SuffixTable.compare suffixes 9 2 3 2).value

/- Give a the value 1, b the value 2 and n the value 3. The last
column for the marked word 0banana is annb0aa. -/
def banana := [2,1,3,1,3,1]
#guard BurrowsWheeler.unmark [1,3,3,2,0,1,1] == banana
#guard (BurrowsWheeler.transform (0::banana)).1 == [1,3,3,2,0,1,1]

example (xs : List ℕ) (marker : 0 ∉ xs) :
    BurrowsWheeler.unmark (BurrowsWheeler.transform (0::xs)).1 = xs :=
  BurrowsWheeler.unmark_spec marker

/- A suffix automaton distinguishes words that occur only inside
the text from words that reach its end. For 0101 the nonempty factors
are 0, 1, 01, 10, 010, 101 and 0101. -/
def factors := (SuffixAutomaton.build ([0,1,0,1] : List (Fin 2))).value
#guard (SuffixAutomaton.matchWord factors [0,1,0]).value == (false,true)
#guard (SuffixAutomaton.matchWord factors [0,1]).value == (true,true)
#guard (SuffixAutomaton.matchWord factors [1,1]).value == (false,false)
#guard SuffixAutomaton.distinct factors == 7

/- A Lyndon word is smaller than each of its proper nonempty
suffixes. Duval emits the factors in nonincreasing order. -/
#guard (Duval.factor [2,0,1,0,1,0]).value == [[2],[0,1],[0,1],[0]]
#guard (Duval.rotation [2,0,1,0,1,0]).value == [0,1,0,1,0,2]
#guard (Duval.rotation [1,0,1,0]).value == [0,1,0,1]

example (w : List ℕ) (fs : List (List ℕ)) (ok : Duval.Factors w fs) :
    fs = (Duval.factor w).value :=
  ok.unique (Duval.factor_spec w).1

end TextSearch
