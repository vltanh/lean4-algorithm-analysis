module
public import AlgorithmAnalysis.DynamicProgramming.Intervals
public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Optimal play when removing an endpoint

Players alternate taking the first or last remaining number. Scores are
signed and every number must be taken. For a target `t`, the opponent must
be unable to force `total - t + 1` on the remaining interval.
-/

@[expose] public section
namespace AlgorithmAnalysis.Removal

def Guarantees : List ℤ → ℤ → Prop
  | [], t => t ≤ 0
  | x :: xs, t =>
    let cap := (x :: xs).sum - t + 1
    (¬ Guarantees xs cap) ∨ (¬ Guarantees (x :: xs).dropLast cap)
termination_by xs _ => xs.length
decreasing_by all_goals simp

structure Score where
  total : ℤ
  best : ℤ
  deriving Repr

def rule : Intervals.Rule ℤ Score where
  empty := ⟨0,0⟩
  single x := ⟨x,x⟩
  combine x _ left right _ :=
    let total := x + right.total
    ⟨total,total - min left.best right.best⟩

def Exact (xs : List ℤ) (p : Score) :=
  p.total = xs.sum ∧ ∀ t, Guarantees xs t ↔ t ≤ p.best

theorem rule_spec : Intervals.Local rule Exact := by
  constructor
  · exact ⟨rfl,fun _ => by rw [Guarantees]; rfl⟩
  · intro x
    refine ⟨by simp [rule], ?_⟩
    intro t
    rw [Guarantees]
    simp [rule, Guarantees]
    omega
  intro a b mid l r _ hl hr _
  refine ⟨by simp [rule, hr.1], ?_⟩
  intro t
  rw [Guarantees]
  have last : (a :: (mid ++ [b])).dropLast = a :: mid :=
    List.dropLast_concat (l₁ := a :: mid) (b := b)
  simp only [last, hr.2, hl.2, rule, hr.1, List.sum_cons]
  omega

def score (xs : List ℤ) := (Intervals.solve rule xs).map Score.best

theorem score_spec (xs : List ℤ) :
    (score xs).cost = xs.length.choose 2 ∧
    ∀ t, Guarantees xs t ↔ t ≤ (score xs).value := by
  obtain ⟨c,_,best⟩ := rule_spec.solve_spec xs
  exact ⟨c,best⟩

end AlgorithmAnalysis.Removal
