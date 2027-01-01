module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Sum

/-! Clause gadgets. Vertices of the independent-set instance are literal
occurrences, even when variables or entire clauses repeat. -/

@[expose] public section
namespace AlgorithmAnalysis.Clauses

abbrev Vertex (m : ℕ) := Fin m × Fin 3
variable {m : ℕ} {V : Type} (f : Vertex m → V × Bool)

def Sat : Prop := ∃ a : V → Bool, ∀ i, ∃ j, a (f (i,j)).1 = (f (i,j)).2

def clash (x y : Vertex m) := (f x).1 = (f y).1 ∧ (f x).2 ≠ (f y).2

def edge (x y : Vertex m) := x ≠ y ∧ (x.1 = y.1 ∨ clash f x y)

def independent : Prop :=
  ∃ p : Fin m → Vertex m, Function.Injective p ∧ ∀ i j, ¬ edge f (p i) (p j)

theorem reduction : Sat f ↔ independent f := by
  classical
  constructor
  · rintro ⟨a,h⟩
    choose j hj using h
    refine ⟨fun i => (i,j i), fun i k e => congrArg Prod.fst e, ?_⟩
    rintro i k ⟨ne,eq | ⟨eq,diff⟩⟩
    · exact ne (congrArg (fun i => (i,j i)) eq)
    · exact diff ((hj i).symm.trans ((congrArg a eq).trans (hj k)))
  · rintro ⟨p,inj,h⟩
    have unique (i k) (eq : (p i).1 = (p k).1) : i = k := by
      by_contra ne
      exact h i k ⟨inj.ne ne,.inl eq⟩
    have onto := Finite.surjective_of_injective (f := fun i => (p i).1)
      (fun i k => unique i k)
    let a (x : V) := decide (∃ i, (f (p i)).1 = x ∧ (f (p i)).2 = true)
    refine ⟨a,fun v => ?_⟩
    obtain ⟨i,rfl⟩ := onto v
    refine ⟨(p i).2,?_⟩
    change a (f (p i)).1 = (f (p i)).2
    apply Bool.eq_iff_iff.mpr
    simp only [a,decide_eq_true_eq]
    constructor
    · rintro ⟨j,e,t⟩
      by_contra bad
      have diff : (f (p i)).2 ≠ (f (p j)).2 := by rwa [t]
      exact h i j ⟨fun q => diff (by rw [q]),.inr ⟨e.symm,diff⟩⟩
    · exact fun t => ⟨i,rfl,t⟩

/- The graph generator emits three triangle edges per clause and tests
each cross-clause pair once. Only conflicting pairs are retained. -/
open scoped Classical in
noncomputable def edges :=
  3*m + ∑ i : Fin m, ∑ j : Fin i.val, ∑ a : Fin 3, ∑ b : Fin 3,
    if clash f (i,a) (⟨j.val,j.isLt.trans i.isLt⟩,b) then 1 else 0

theorem size : Fintype.card (Vertex m) = 3*m ∧ edges f ≤ 3*m+9*m.choose 2 := by
  classical
  refine ⟨by simp [Vertex,mul_comm], Nat.add_le_add_left ?_ _⟩
  have h : (∑ i : Fin m, i.val) = m.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x), Finset.sum_range_id, Nat.choose_two_right]
  rw [← h, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have e : 9*i.val = ∑ _ : Fin i.val, ∑ _ : Fin 3, ∑ _ : Fin 3, (1 : ℕ) := by
    simp [mul_comm]
  rw [e]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => by split <;> decide

abbrev Color := Fin 3

/-- A triangle on two fresh vertices and z, and one wire to each input. -/
def gate (x y z : Color) : Prop :=
  ∃ a b : Color, a ≠ x ∧ b ≠ y ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z

theorem gate_iff : ∀ x y z : Color, gate x y z ↔ (x = y → z = x) := by
  unfold gate
  decide

def color (x : Bool) : Color := if x then 1 else 0

theorem clause : ∀ x y z : Bool,
    (∃ t, gate (color x) (color y) t ∧ gate t (color z) 1) ↔
    (x = true ∨ y = true ∨ z = true) := by
  simp only [gate_iff]
  decide

/-- Normalize the base triangle to false, true, neutral. Each variable
and its complement are adjacent to each other and to neutral, hence
their colors are uniquely specified by one Boolean. -/
def colorable : Prop :=
  ∃ a : V → Bool, ∀ i,
    let l := fun j => color (decide (a (f (i,j)).1 = (f (i,j)).2))
    ∃ t, gate (l 0) (l 1) t ∧ gate t (l 2) 1

theorem color_reduction : colorable f ↔ Sat f := by
  simp only [colorable, Sat, clause, decide_eq_true_eq]
  simp [Fin.exists_fin_succ]

end AlgorithmAnalysis.Clauses
