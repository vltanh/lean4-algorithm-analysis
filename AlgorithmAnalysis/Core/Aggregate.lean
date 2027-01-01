module
public import Mathlib.Data.List.MinMax

/-! Ordered associative reductions with an empty value for empty slices. -/
@[expose] public section
namespace AlgorithmAnalysis.Windows
variable {α : Type} (op : α → α → α)

def reduce : List α → Option α
  | [] => none
  | x :: xs => Option.merge op (some x) (reduce xs)

theorem reduce_append [Std.Associative op] (xs ys : List α) :
    reduce op (xs ++ ys) = Option.merge op (reduce op xs) (reduce op ys) := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    rw [List.cons_append, reduce, reduce, ih, Std.Associative.assoc (op := Option.merge op)]

theorem reduce_min [Min α] [Std.Associative (min : α → α → α)] (xs : List α) : reduce min xs = xs.min? := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [reduce, ih, List.min?_cons]
    cases ys.min? <;> rfl

theorem reduce_max [Max α] [Std.Associative (max : α → α → α)] (xs : List α) : reduce max xs = xs.max? := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [reduce, ih, List.max?_cons]
    cases ys.max? <;> rfl

end AlgorithmAnalysis.Windows
