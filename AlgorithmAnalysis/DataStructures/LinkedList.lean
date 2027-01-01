module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Operations on immutable singly linked lists

A construction charge counts a new cons cell. A traversal charge counts
following one tail. Head reads, pattern matches and call frames are free.
-/

@[expose] public section
namespace AlgorithmAnalysis.LinkedList
open Measured
variable {α : Type}

inductive Cell where | cons
inductive Advance where | tail

/-- Concatenation copies the left spine and shares the right list. -/
def append : List α → List α → Measured Cell (List α)
  | [], ys => .pure ys
  | x::xs, ys => (append xs ys).bind fun tail => tick Cell (x::tail)

theorem append_spec (xs ys : List α) :
    (append xs ys).value = xs ++ ys ∧ (append xs ys).cost = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp [append, Measured.bind, tick, ih.1, ih.2]

def byAppend : List α → Measured Cell (List α)
  | [] => .pure []
  | x::xs => (byAppend xs).bind fun ys =>
      (tick Cell [x]).bind (append ys)

theorem byAppend_spec (xs : List α) :
    (byAppend xs).value = xs.reverse ∧ (byAppend xs).cost = (xs.length+1).choose 2 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [byAppend]
    simp only [Measured.bind, tick, ih.1, ih.2, (append_spec _ _).1,
      (append_spec _ _).2, List.length_reverse, List.reverse_cons, List.length_cons]
    rw [Nat.choose_succ_succ' (xs.length + 1) 1, Nat.choose_one_right, show 1 + 1 = 2 by rfl]
    exact ⟨trivial, by omega⟩

def onto : List α → List α → Measured Cell (List α)
  | [], acc => .pure acc
  | x::xs, acc => (tick Cell (x::acc)).bind (onto xs)

theorem onto_spec (xs acc : List α) :
    (onto xs acc).value = xs.reverse ++ acc ∧ (onto xs acc).cost = xs.length := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [onto]
    simp [Measured.bind, tick, (ih _).1, (ih _).2, Nat.add_comm]

def reverse (xs : List α) := onto xs []

theorem reverse_spec (xs : List α) :
    (reverse xs).value = xs.reverse ∧ (reverse xs).cost = xs.length := by
  simpa [reverse] using onto_spec xs []

theorem savings (xs : List α) :
    (byAppend xs).value = (reverse xs).value ∧
    (byAppend xs).cost = (reverse xs).cost + xs.length.choose 2 := by
  rw [(byAppend_spec xs).1, (reverse_spec xs).1, (byAppend_spec xs).2,
    (reverse_spec xs).2, Nat.choose_succ_succ' xs.length 1, Nat.choose_one_right]
  exact ⟨rfl, rfl⟩

/-- The fast cursor takes two steps for each step of the slow cursor. -/
def race : List α → List α → Measured Advance (Option α)
  | _::_::fast, _::slow =>
    let q := race fast slow
    ⟨q.value, 3 + q.cost⟩
  | _, slow => .pure slow.head?

theorem race_spec (fast slow : List α) (h : fast.length / 2 ≤ slow.length) :
    (race fast slow).value = slow[fast.length/2]? ∧
    (race fast slow).cost = 3 * (fast.length/2) := by
  match fast, slow with
  | [], w => cases w <;> simp [race, Measured.pure]
  | [_], w => cases w <;> simp [race, Measured.pure]
  | _::_::_, [] => simp only [List.length_nil, List.length_cons] at h; omega
  | a::b::fast, x::slow =>
    simp only [List.length_cons] at h
    obtain ⟨value, bill⟩ := race_spec fast slow (by omega)
    rw [race]
    simp only [List.length_cons, value, bill, show (fast.length + 1 + 1)/2 =
      fast.length/2 + 1 by omega, List.getElem?_cons_succ]
    exact ⟨trivial, by omega⟩

/-- Select the right middle entry on a list of even length. -/
def middle (xs : List α) := race xs xs

theorem middle_spec (xs : List α) :
    (middle xs).value = xs[xs.length/2]? ∧ (middle xs).cost = 3 * (xs.length/2) :=
  race_spec xs xs (by omega)

def lead : ℕ → List α → Measured Advance (Option (List α))
  | 0, xs => .pure (some xs)
  | _+1, [] => .pure none
  | k+1, _::xs =>
    let q := lead k xs
    ⟨q.value, 1+q.cost⟩

theorem lead_spec (k : ℕ) (xs : List α) :
    (lead k xs).value = (if k ≤ xs.length then some (xs.drop k) else none) ∧
    (lead k xs).cost = min k xs.length := by
  induction k generalizing xs with
  | zero => simp [lead, Measured.pure]
  | succ k ih =>
    cases xs with
    | nil => simp [lead, Measured.pure]
    | cons x xs =>
      rw [lead, List.length_cons]
      simp only [(ih xs).1, (ih xs).2, Nat.succ_le_succ_iff, List.drop_succ_cons]
      exact ⟨trivial, by omega⟩

def together : List α → List α → Measured Advance (Option α)
  | _::front, _::back =>
    let q := together front back
    ⟨q.value, 2+q.cost⟩
  | _, back => .pure back.head?

theorem together_spec (front back : List α) (h : front.length ≤ back.length) :
    (together front back).value = back[front.length]? ∧
    (together front back).cost = 2 * front.length := by
  induction front generalizing back with
  | nil => cases back <;> simp [together, Measured.pure]
  | cons x front ih =>
    cases back with
    | nil => simp at h
    | cons y back =>
      have ⟨value, bill⟩ := ih back (by simpa using h)
      rw [together]
      simp only [value, bill, List.length_cons, List.getElem?_cons_succ]
      exact ⟨trivial, by omega⟩

/-- Zero selects the last element. A gap of `k+1` selects position `k`
from the end, with no preliminary length computation. -/
def fromEnd (xs : List α) (k : ℕ) :=
  (lead (k+1) xs).bind fun front =>
    match front with
    | none => Measured.pure none
    | some p => together p xs

theorem fromEnd_spec (xs : List α) (k : ℕ) :
    (fromEnd xs k).value = xs.reverse[k]? ∧
    (fromEnd xs k).cost = xs.length + (xs.length - (k+1)) := by
  unfold fromEnd
  simp only [Measured.bind, (lead_spec (k+1) xs).1, (lead_spec (k+1) xs).2]
  by_cases h : k+1 ≤ xs.length
  · simp only [ite_eq_left h]
    obtain ⟨v, c⟩ := together_spec (xs.drop (k+1)) xs (by simp)
    rw [List.getElem?_reverse (by omega)]
    simp only [v, c, List.length_drop, show xs.length-1-k = xs.length-(k+1) by omega]
    exact ⟨trivial, by omega⟩
  · simp only [ite_eq_right h]
    rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
    exact ⟨rfl, by dsimp only [Measured.pure]; omega⟩

end AlgorithmAnalysis.LinkedList
