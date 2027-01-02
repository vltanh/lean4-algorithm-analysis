module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Int.Basic

/-!
# Selecting an eligible arc

A scan compares the score of each eligible entry with the minimum
over the remaining suffix. Ties go to the leftmost minimizer.
-/
@[expose] public section
namespace AlgorithmAnalysis.ArcSelect
open Measured
variable {α : Type}

inductive Inspection where
  | inspect

def improve (w : α → ℤ) (a : α) : Option α → Option α
  | none => some a
  | some b => if w a ≤ w b then some a else some b

def scan (p : α → Bool) (w : α → ℤ) : List α → Measured Inspection (Option α)
  | [] => Measured.pure none
  | a :: l =>
    (scan p w l).bind fun b => tick Inspection (if p a then improve w a b else b)

def Chosen (p : α → Bool) (w : α → ℤ) (l : List α) : Option α → Prop
  | none => ∀ a ∈ l, ¬ p a
  | some b => b ∈ l ∧ p b ∧ ∀ a ∈ l, p a → w b ≤ w a

theorem scan_spec (p : α → Bool) (w : α → ℤ) (l : List α) :
    (scan p w l).cost = l.length ∧ Chosen p w l (scan p w l).value := by
  induction l with
  | nil => simp [scan,Measured.pure,Chosen]
  | cons a l ih =>
    obtain ⟨cost,ok⟩ := ih
    simp only [scan,Measured.bind,tick,cost,List.length_cons,true_and]
    cases b : (scan p w l).value with
    | none =>
      rw [b] at ok
      simp only [Chosen] at ok
      split <;> simp [Chosen,improve] <;> grind
    | some e =>
      rw [b] at ok
      simp only [Chosen] at ok
      simp only [improve]
      split <;> try split
      all_goals simp [Chosen]; grind

end AlgorithmAnalysis.ArcSelect
