module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Tactic.FinCases

/-! Two-table cuckoo lookup and an obstruction to insertion. -/

@[expose] public section
namespace AlgorithmAnalysis.Cuckoo
variable {K B : Type} [DecidableEq K]
inductive Probes
structure Tables (K B : Type) where
  left : B → Option K
  right : B → Option K

variable (f g : K → B) (t : Tables K B)

def present (x : K) := t.left (f x) = some x ∨ t.right (g x) = some x

def find (x : K) : Measured Probes Bool :=
  if t.left (f x) = some x then ⟨true,1⟩ else ⟨decide (t.right (g x) = some x),2⟩

theorem lookup (x : K) : ((find f g t x).value = true ↔ present f g t x) ∧
    (find f g t x).cost ≤ 2 ∧ (¬ present f g t x → (find f g t x).cost = 2) := by
  by_cases h : t.left (f x) = some x <;> simp [find,present,h]

omit [DecidableEq K] in
theorem impossible (x y z : K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (u : f x = f y) (v : f x = f z) (a : g x = g y) (b : g x = g z) :
    ¬ (present f g t x ∧ present f g t y ∧ present f g t z) := by
  simp only [present,← u,← v,← a,← b]
  rintro ⟨h|h,i|i,j|j⟩ <;> grind

/-- Even an arbitrarily large pair of tables can require rehashing. -/
theorem rebuild (b : B) :
    let h : Fin 3 → B := fun _ => b
    (∃ t : Tables (Fin 3) B, present h h t 0 ∧ present h h t 1) ∧
    ¬ ∃ t : Tables (Fin 3) B, ∀ x, present h h t x := by
  intro h
  refine ⟨⟨⟨fun _ => some 0,fun _ => some 1⟩,.inl rfl,.inr rfl⟩,?_⟩
  rintro ⟨s,p⟩
  exact impossible h h s 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    ⟨p 0,p 1,p 2⟩

end AlgorithmAnalysis.Cuckoo
