module
public import AlgorithmAnalysis.DataStructures.LinkedList
public meta import AlgorithmAnalysis.DataStructures.LinkedList

/-! # Delivering records in order

A stack of pending records has the latest at its head. Reverse it before
joining it to a stream that is already in order.
-/
@[expose] public section
namespace Records
open AlgorithmAnalysis

def stack := [4, 3, 2, 1]
def rest := [5, 6]

#eval LinkedList.byAppend stack
#eval LinkedList.reverse stack
#eval LinkedList.onto stack rest
#guard (LinkedList.byAppend stack).cost == 10
#guard (LinkedList.reverse stack).cost == 4
#guard (LinkedList.onto stack rest).value == [1, 2, 3, 4, 5, 6]

def separate {α : Type} (xs ys : List α) :=
  (LinkedList.reverse xs).bind fun r => LinkedList.append r ys

/-- Starting the accumulator at `ys` saves a copy of the reversed list. -/
theorem fuse {α : Type} (xs ys : List α) :
    (separate xs ys).value = (LinkedList.onto xs ys).value ∧
    (separate xs ys).cost = (LinkedList.onto xs ys).cost + xs.length := by
  obtain ⟨v, c⟩ := LinkedList.reverse_spec xs
  obtain ⟨u, d⟩ := LinkedList.onto_spec xs ys
  simp [separate, Measured.bind, v, c, d, u, (LinkedList.append_spec _ _).1,
    (LinkedList.append_spec _ _).2]

#eval LinkedList.middle stack
#eval LinkedList.fromEnd stack 0
#guard (LinkedList.middle stack).value == some 2
#guard (LinkedList.fromEnd stack 0).value == some 1
#guard (LinkedList.fromEnd stack 4).value == none

end Records
