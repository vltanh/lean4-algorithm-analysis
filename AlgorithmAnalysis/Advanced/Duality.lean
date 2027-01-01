module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Dense LP certificates and threshold rounding, over ordered rings. -/

@[expose] public section
namespace AlgorithmAnalysis
open Finset
variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

namespace LinearCertificate
def dot (c x : J → R) := ∑ j, c j * x j

variable (A : I → J → R) (b : I → R) (c : J → R)

def Primal (x : J → R) : Prop := (∀ j, 0 ≤ x j) ∧ ∀ i, dot (A i) x ≤ b i

def Dual (y : I → R) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ dot (fun i => A i j) y

theorem weak {x : J → R} {y : I → R} (p : Primal A b x) (d : Dual A c y) :
    dot c x ≤ dot b y := by
  calc
    _ ≤ ∑ j, dot (fun i => A i j) y * x j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (d.2 j) (p.1 j)
    _ = ∑ i, dot (A i) x * y i := by
      simp only [dot, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p.2 i) (d.1 i)

inductive Products

def inner (c x : J → R) : Measured Products R := ⟨dot c x, ∑ _ : J, 1⟩

/-- Evaluate both objectives and every row and column, even upon failure. -/
def check (x : J → R) (y : I → R) : Measured Products Prop :=
  let rows := fun i => inner (A i) x
  let cols := fun j => inner (fun i => A i j) y
  let l := inner c x
  let r := inner b y
  ⟨((∀ j, 0 ≤ x j) ∧ ∀ i, (rows i).value ≤ b i) ∧
   ((∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ (cols j).value) ∧ l.value = r.value,
   (∑ i, (rows i).cost) + (∑ j, (cols j).cost) + l.cost + r.cost⟩

omit [IsStrictOrderedRing R] in
theorem exact_cost (x : J → R) (y : I → R) :
    (check A b c x y).cost =
      2 * Fintype.card I * Fintype.card J + Fintype.card J + Fintype.card I := by
  simp [check, inner]
  ring

theorem optimal (x : J → R) (y : I → R) (h : (check A b c x y).value) :
    Primal A b x ∧ Dual A c y ∧ (∀ z, Primal A b z → dot c z ≤ dot c x) ∧
    (∀ w, Dual A c w → dot b y ≤ dot b w) := by
  change Primal A b x ∧ Dual A c y ∧ dot c x = dot b y at h
  exact ⟨h.1, h.2.1, fun _ p => (weak A b c p h.2.1).trans_eq h.2.2.symm,
    fun _ d => h.2.2.symm.trans_le (weak A b c h.1 d)⟩
end LinearCertificate

namespace HalfCover
def round (x : J → R) (v : J) : R := if 1 ≤ 2*x v then 1 else 0

theorem cover (edge : J → J → Prop) (w x : J → R) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (feasible : ∀ i j, edge i j → 1 ≤ x i + x j) :
    (∀ i j, edge i j → round x i = 1 ∨ round x j = 1) ∧
    (∑ i, w i * round x i) ≤ 2 * ∑ i, w i * x i := by
  constructor
  · intro i j h
    unfold round
    split
    · exact Or.inl rfl
    · right
      rw [ite_eq_left (by linarith [feasible i j h])]
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    unfold round
    split
    · assumption
    · linarith [hx i]

end HalfCover
end AlgorithmAnalysis
