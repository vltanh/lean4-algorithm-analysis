module
public import Mathlib.Data.List.Lex

/-! # Lexicographic order under truncation -/
@[expose] public section
namespace AlgorithmAnalysis.WordOrder

theorem take_mono {α : Type} [LinearOrder α] {u v : List α} (h : u ≤ v) (k : ℕ) :
    u.take k ≤ v.take k := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    rcases lt_or_eq_of_le h with lt | rfl
    · cases lt with
      | nil => exact le_of_lt List.Lex.nil
      | rel a => exact le_of_lt (List.Lex.rel a)
      | cons t => exact List.cons_le_cons _ (ih (le_of_lt t))
    · exact le_rfl

end AlgorithmAnalysis.WordOrder
