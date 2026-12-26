module
public import AlgorithmAnalysis.Core.Cost

/-!
# Predicates with nonuniform costs

Filtering tests each occurrence. Existential search stops at the first
success. Both rules accept the same local specification for the predicate.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
variable {α u : Type}

def any (p : α → Measured u Bool) : List α → Measured u Bool
  | [] => .pure false
  | x::xs => (p x).bind fun b => if b then .pure true else any p xs

def filter (p : α → Measured u Bool) : List α → Measured u (List α)
  | [] => .pure []
  | x::xs => (p x).bind fun b =>
    (filter p xs).map fun ys => if b then x::ys else ys

theorem any_spec (p : α → Measured u Bool) (test : α → Bool) (budget : α → Nat)
    (one : ∀ x, (p x).Ensures (budget x) (· = test x)) (xs : List α) :
    (any p xs).Ensures (xs.map budget).sum (· = xs.any test) := by
  induction xs with
  | nil => exact ⟨.refl, rfl⟩
  | cons x xs ih =>
    obtain ⟨bound, value⟩ := one x
    obtain ⟨le, eq⟩ := ih
    cases hit : test x <;>
      simp [any, Ensures, bind, pure, value, hit, eq] <;> omega

theorem filter_exact (p : α → Measured u Bool) (xs : List α) :
    (filter p xs).value = xs.filter (fun x => (p x).value) ∧
      (filter p xs).cost = (xs.map (fun x => (p x).cost)).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp [filter, bind, map, ih.1, ih.2, List.filter_cons]

theorem filter_spec (p : α → Measured u Bool) (test : α → Bool) (budget : α → Nat)
    (one : ∀ x, (p x).Ensures (budget x) (· = test x)) (xs : List α) :
    (filter p xs).Ensures (xs.map budget).sum (· = xs.filter test) := by
  induction xs with
  | nil => exact ⟨.refl, rfl⟩
  | cons x xs ih =>
    obtain ⟨bound, value⟩ := one x
    obtain ⟨le, eq⟩ := ih
    simp [filter, Ensures, bind, map, value, eq, List.filter_cons]
    omega

end AlgorithmAnalysis.Measured
