module
public import AlgorithmAnalysis.Core.Complexity
public meta import AlgorithmAnalysis.Core.Complexity

@[expose] public section
/-! # Find an item and count equality tests

One comparison is charged at each nonempty step. Returning early costs
no further comparisons, even when more elements remain in the list.
-/
open AlgorithmAnalysis AlgorithmAnalysis.Bounds
namespace EarlyExit

inductive Comparison | equality

def contains (key : Nat) : List Nat → Measured Comparison Bool
  | [] => pure false
  | x :: xs => do
    let hit ← Measured.tick Comparison (key == x)
    if hit then return true
    contains key xs

#eval contains 7 [7, 2, 7, 3]
#eval contains 7 [2, 3, 7, 5]
#eval contains 7 [2, 3, 5, 8]

#guard (contains 7 []).cost == 0
#guard (contains 7 [7, 2, 7, 3]).cost == 1
#guard (contains 7 [2, 3, 7, 5]).cost == 3
#guard !(contains 7 [2, 3, 5, 8]).value

theorem contains_spec (key : Nat) (xs : List Nat) :
    (contains key xs).Ensures xs.length (fun found => found = true ↔ key ∈ xs) := by
  induction xs with
  | nil => simp [contains, Measured.Ensures]
  | cons x xs ih =>
    by_cases h : key = x
    · simp [contains, Measured.Ensures, h]
    · obtain ⟨cost, correct⟩ := ih
      simp [contains, Measured.Ensures, h, correct, Nat.add_comm, cost]

/-- The filter describes which inputs get large. Correctness holds on every input. -/
theorem linear (key : Nat) (l : Filter (List Nat)) :
    Verifies l (contains key) (fun xs found => found = true ↔ key ∈ xs) List.length :=
  Verifies.of_ensures l (contains_spec key)


/-- The first position is zero-based. An absent key consumes the whole list. -/
theorem exact_cost (key : Nat) (xs : List Nat) :
    (contains key xs).cost = min xs.length (xs.idxOf key + 1) := by
  induction xs with
  | nil => simp [contains]
  | cons x xs ih =>
    by_cases h : key = x
    · simp [contains, h]
    · simp [contains, h, List.idxOf_cons_ne xs (Ne.symm h), ih]
      omega

def many (xs keys : List Nat) :=
  Measured.batch (fun key => contains key xs) keys

#eval many [5, 7, 9] [7, 3, 7]
#guard (many [5, 7, 9] [7, 3, 7]).cost == 7
#guard (many [5, 7, 9] [7, 3, 7]).value == [true, false, true]

theorem many_spec (xs keys : List Nat) :
    (many xs keys).Ensures (keys.length * xs.length)
      (List.Forall₂ (fun key found => found = true ↔ key ∈ xs) keys) := by
  have h := Measured.batch_spec (fun key => contains key xs) keys (fun _ => xs.length)
    (fun key found => found = true ↔ key ∈ xs) (fun key _ => contains_spec key xs)
  simpa [many] using h

end EarlyExit
