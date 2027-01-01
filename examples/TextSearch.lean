module
public import AlgorithmAnalysis.DataStructures.Trie
public import AlgorithmAnalysis.Sequences.Substring
public meta import AlgorithmAnalysis.DataStructures.Trie
public meta import AlgorithmAnalysis.Sequences.Substring

/-! # Dictionary keys, prefixes and occurrences

The same UTF-8 bytes can serve as dictionary keys or pattern symbols.
Offsets and pattern lengths below count bytes, starting at position zero.
-/
@[expose] public section
namespace TextSearch
open AlgorithmAnalysis Trie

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

end TextSearch
