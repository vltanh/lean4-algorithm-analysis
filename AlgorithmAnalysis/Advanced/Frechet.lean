module
public import AlgorithmAnalysis.DynamicProgramming.Grid
public import Mathlib.Order.WithBot

/-! Bottleneck coupling over two sequences. Infinity rules out unmatched
tails, except for the empty pair. No metric laws are needed. -/

@[expose] public section
namespace AlgorithmAnalysis.Frechet
variable {α β : Type} (d : α → β → ℕ)

inductive Couple (k : ℕ) : List α → List β → Prop
  | done : Couple k [] []
  | left {x xs y ys} (ok : d x y ≤ k) (more : Couple k xs (y::ys)) :
      Couple k (x::xs) (y::ys)
  | right {x xs y ys} (ok : d x y ≤ k) (more : Couple k (x::xs) ys) :
      Couple k (x::xs) (y::ys)
  | both {x xs y ys} (ok : d x y ≤ k) (more : Couple k xs ys) :
      Couple k (x::xs) (y::ys)

def rule : Grid.Rule α β (WithTop ℕ) where
  right := fun ys => if ys.isEmpty then ↑(0 : ℕ) else ⊤
  bottom := fun _ => ⊤
  combine := fun x y u v w => max ↑(d x y) (min u (min v w))

def solve (xs : List α) (ys : List β) := Grid.solve (rule d) xs ys

theorem exact (xs : List α) (ys : List β) :
    (solve d xs ys).cost = xs.length * ys.length ∧
    ∀ k : ℕ, (solve d xs ys).value ≤ ↑k ↔ Couple d k xs ys := by
  apply Grid.solve_spec (rule d)
    (fun u v z => ∀ k : ℕ, z ≤ ↑k ↔ Couple d k u v)
  · intro l k
    cases l with
    | nil =>
      exact ⟨fun _ => .done, fun _ => WithTop.coe_le_coe.mpr (Nat.zero_le k)⟩
    | cons =>
      constructor
      · simp [rule]
      · intro h; cases h
  · intro x l k
    constructor
    · simp [rule]
    · intro h; cases h
  · intro x l y r u v w hu hv hw k
    simp only [rule, max_le_iff, min_le_iff, WithTop.coe_le_coe, hu k, hv k, hw k]
    constructor
    · rintro ⟨h, p | p | p⟩
      · exact .left h p
      · exact .right h p
      · exact .both h p
    · intro h
      cases h with
      | left a b => exact ⟨a,Or.inl b⟩
      | right a b => exact ⟨a,Or.inr (.inl b)⟩
      | both a b => exact ⟨a,Or.inr (.inr b)⟩

end AlgorithmAnalysis.Frechet
