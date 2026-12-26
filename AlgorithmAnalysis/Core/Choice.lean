module
public import AlgorithmAnalysis.Core.Cost

/-!
# Choosing by a budget

The two alternatives implement a common specification. They are thunks,
so the unselected alternative incurs no events. The model counts events
in the selected computation. The caller can charge for computing budgets
separately with `pay`.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
variable {u α β : Type}

def cheaper (a b : Nat) (left right : Unit → Measured u α) : Measured u α :=
  if a ≤ b then left () else right ()

theorem cheaper_spec {a b : Nat} {left right : Unit → Measured u α} {P : α → Prop}
    (l : (left ()).Ensures a P) (r : (right ()).Ensures b P) :
    (cheaper a b left right).Ensures (min a b) P := by
  unfold cheaper
  split
  · next h => rwa [Nat.min_eq_left h]
  · next h => rwa [Nat.min_eq_right (Nat.le_of_not_ge h)]

/-- A batch with a common per-query budget preserves the order of all answers. -/
theorem batch_uniform (f : α → Measured u β) (answer : α → β) (b : Nat)
    (ok : ∀ x, (f x).Ensures b (fun y => y = answer x)) (xs : List α) :
    (batch f xs).Ensures (xs.length * b) (fun ys => ys = xs.map answer) := by
  have paid := (batch_spec f xs (fun _ => b) (fun x y => y = answer x)
    (fun x _ => ok x)).1
  have total : (xs.map fun _ => b).sum = xs.length * b := by
    clear paid
    induction xs with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [total] at paid
  refine ⟨paid, ?_⟩
  rw [(batch_exact f xs).1]
  exact congrArg (fun g => xs.map g) (funext fun x => (ok x).2)

end AlgorithmAnalysis.Measured
