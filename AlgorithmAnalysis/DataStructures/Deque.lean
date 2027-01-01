module
public import AlgorithmAnalysis.Core.Cost

/-!
# An array queue with deletion at either end

Entries before the first live index can be reclaimed when they outnumber
the remaining entries. That index pays for the copies made by compaction.
Array allocation, resizing by the runtime and element access are separate.
-/
@[expose] public section
namespace AlgorithmAnalysis

structure Deque (α : Type) where
  data : Array α
  first : Nat
  half : 2 * first ≤ data.size

namespace Deque
open Measured
variable {α : Type}

inductive Copy where | entry

def empty : Deque α := ⟨#[],0,by simp⟩

def entries (q : Deque α) := q.data.toList.drop q.first

def size (q : Deque α) := q.data.size - q.first

theorem length (q : Deque α) : q.entries.length = q.size := by
  simp [entries,size]

theorem slots (q : Deque α) : q.data.size ≤ 2 * q.size := by
  have := q.half
  unfold size
  omega

def front (q : Deque α) := q.data[q.first]?

def back (q : Deque α) := q.data.back?

theorem front_eq (q : Deque α) : q.front = q.entries.head? := by
  simp [entries,front]

theorem back_eq (q : Deque α) : q.back = q.entries.getLast? := by
  simp only [entries,back,List.getLast?_drop,Array.length_toList,Array.getLast?_toList]
  split
  · have := q.half
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_none (by omega)]
  · rfl

def push (q : Deque α) (x : α) : Deque α :=
  ⟨q.data.push x,q.first,by simpa using Nat.le_succ_of_le q.half⟩

theorem push_eq (q : Deque α) (x : α) : (q.push x).entries = q.entries ++ [x] := by
  have := q.half
  simp only [push,entries,Array.toList_push]
  exact List.drop_append_of_le_length (by simp; omega)

def compact (a : Array α) (i : Nat) : Measured Copy (Deque α) :=
  if h : 2*i ≤ a.size then .pure ⟨a,i,h⟩
  else ⟨⟨a.extract i a.size,0,by simp⟩,a.size-i⟩

theorem compact_spec (a : Array α) (i : Nat) :
    (compact a i).value.entries = a.toList.drop i ∧
    (compact a i).cost + (compact a i).value.first ≤ i := by
  unfold compact
  split
  · exact ⟨rfl,by simp [Measured.pure]⟩
  · simp only [entries,Array.toList_extract,List.drop_zero,List.extract_eq_take_drop]
    refine ⟨List.take_of_length_le (by simp),by omega⟩

def popFront (q : Deque α) := compact q.data (q.first+1)

def popBack (q : Deque α) := compact q.data.pop q.first

theorem popFront_spec (q : Deque α) :
    q.popFront.value.entries = q.entries.tail ∧
    q.popFront.cost + q.popFront.value.first ≤ q.first+1 := by
  rw [show q.entries.tail = q.data.toList.drop (q.first+1) from List.tail_drop]
  exact compact_spec _ _

theorem popBack_spec (q : Deque α) :
    q.popBack.value.entries = q.entries.dropLast ∧
    q.popBack.cost + q.popBack.value.first ≤ q.first := by
  obtain ⟨view,c⟩ := compact_spec q.data.pop q.first
  refine ⟨?_, c⟩
  rw [popBack,view,Array.toList_pop,entries,List.dropLast_eq_take,List.drop_take,
    List.dropLast_eq_take,List.length_drop]
  congr 1
  omega

/-- Insertions use the back. Either end can be removed. -/
inductive Op (α : Type) where
  | add (x : α)
  | removeFront
  | removeBack

def apply (q : Deque α) : Op α → Measured Copy (Deque α)
  | .add x => .pure (q.push x)
  | .removeFront => q.popFront
  | .removeBack => q.popBack

def edit (xs : List α) : Op α → List α
  | .add x => xs ++ [x]
  | .removeFront => xs.tail
  | .removeBack => xs.dropLast

def credit : Op α → Nat
  | .removeFront => 1
  | _ => 0

theorem apply_spec (q : Deque α) (op : Op α) :
    (q.apply op).value.entries = edit q.entries op ∧
    (q.apply op).cost + (q.apply op).value.first ≤ q.first + credit op := by
  cases op with
  | add x => exact ⟨q.push_eq x,by simp [apply,Measured.pure,push,credit]⟩
  | removeFront => exact q.popFront_spec
  | removeBack => exact q.popBack_spec

def run (q : Deque α) : List (Op α) → Measured Copy (Deque α)
  | [] => .pure q
  | op :: ops => (q.apply op).bind fun r => r.run ops

/-- Front removals fund all explicit copies, even when rear deletions trigger compaction. -/
theorem run_spec (q : Deque α) (ops : List (Op α)) :
    (q.run ops).value.entries = ops.foldl edit q.entries ∧
    (q.run ops).cost + (q.run ops).value.first ≤ q.first + (ops.map credit).sum := by
  induction ops generalizing q with
  | nil => simp [run,Measured.pure]
  | cons op ops ih =>
    obtain ⟨view,paid⟩ := q.apply_spec op
    obtain ⟨next,bound⟩ := ih (q.apply op).value
    simp only [run,Measured.bind,List.foldl_cons,List.map_cons,List.sum_cons]
    exact ⟨by rw [next,view], by omega⟩

end Deque
end AlgorithmAnalysis
