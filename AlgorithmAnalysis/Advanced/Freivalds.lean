module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-! Finite counting probabilities, with all denominators cleared. -/

@[expose] public section
namespace AlgorithmAnalysis

namespace Trials
variable {Ω : Type} [Fintype Ω]

open scoped Classical in
noncomputable def count (p : Ω → Prop) := Fintype.card {x // p x}

theorem repeat_exact (p : Ω → Prop) (r : ℕ) :
    count (fun t : Fin r → Ω => ∀ i, p (t i)) = count p ^ r := by
  classical
  let e : {t : Fin r → Ω // ∀ i, p (t i)} ≃ (Fin r → {x // p x}) :=
    ⟨fun t i => ⟨t.val i, t.property i⟩, fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩,
     fun _ => rfl, fun _ => rfl⟩
  unfold count
  trans Fintype.card {t : Fin r → Ω // ∀ i, p (t i)}
  · congr 1
    exact Subsingleton.elim _ _
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_fun, Fintype.card_fin])

theorem amplify (p : Ω → Prop) (q r : ℕ) (h : q * count p ≤ Fintype.card Ω) :
    q^r * count (fun t : Fin r → Ω => ∀ i, p (t i)) ≤ Fintype.card (Fin r → Ω) := by
  rw [repeat_exact, ← mul_pow, Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left h _

theorem pair_bound (p : Ω → Prop) (f : Ω → Ω) (inv : Function.Involutive f)
    (sep : ∀ x, p x → ¬ p (f x)) : 2 * count p ≤ Fintype.card Ω := by
  classical
  have le := Fintype.card_le_of_injective
    (fun x : {x // p x} => (⟨f x.val, sep _ x.property⟩ : {x // ¬ p x}))
    (fun _ _ h => Subtype.ext (inv.injective (congrArg Subtype.val h)))
  rw [Fintype.card_subtype_compl] at le
  unfold count
  omega

end Trials

namespace Freivalds
open Matrix
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R]

def bitVec (x : ι → Bool) : ι → R := fun i => if x i then 1 else 0

def flip (j : ι) (x : ι → Bool) : ι → Bool := fun i => if i = j then !(x i) else x i

omit [Fintype ι] in
theorem flip_twice (j : ι) : Function.Involutive (flip j) := by
  intro x
  funext i
  by_cases h : i = j <;> simp [flip,h]

theorem separated (D : Matrix ι ι R) (j : ι) (h : D.col j ≠ 0)
    (x : ι → Bool) (p : D.mulVec (bitVec x) = 0) :
    D.mulVec (bitVec (flip j x)) ≠ 0 := by
  intro q
  apply h
  rw [← mulVec_single_one]
  cases e : x j with
  | false =>
    have v : (Pi.single j 1 : ι → R) = bitVec (flip j x) - bitVec x := by
      funext i
      by_cases hi : i = j <;> simp [bitVec,flip,hi,e]
    rw [v, mulVec_sub, p, q, sub_zero]
  | true =>
    have v : (Pi.single j 1 : ι → R) = bitVec x - bitVec (flip j x) := by
      funext i
      by_cases hi : i = j <;> simp [bitVec,flip,hi,e]
    rw [v, mulVec_sub, p, q, sub_zero]

variable (A B C : Matrix ι ι R)

inductive Products

/-- Dense matvec, charging all entries even when a vector entry is zero. -/
def mv (M : Matrix ι ι R) (x : ι → R) : Measured Products (ι → R) :=
  ⟨M.mulVec x, ∑ _i : ι, ∑ _j : ι, 1⟩

def test (x : ι → Bool) : Measured Products Prop :=
  let u := mv B (bitVec x)
  let v := mv A u.value
  let w := mv C (bitVec x)
  ⟨v.value = w.value, u.cost + v.cost + w.cost⟩

omit [DecidableEq ι] in
theorem test_spec (x : ι → Bool) :
    ((test A B C x).value ↔ (A*B-C).mulVec (bitVec x) = 0) ∧
    (test A B C x).cost = 3 * Fintype.card ι ^ 2 := by
  simp [test, mv, sub_mulVec, mulVec_mulVec, sub_eq_zero]
  ring

omit [DecidableEq ι] in
theorem cost (r : ℕ) (t : Fin r → ι → Bool) :
    (∑ i, (test A B C (t i)).cost) = 3*r*Fintype.card ι^2 := by
  simp only [fun x => (test_spec A B C x).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem complete (h : A * B = C) (x : ι → Bool) : (test A B C x).value := by
  simp [test, mv, mulVec_mulVec, h]

theorem sound (h : A * B ≠ C) (r : ℕ) :
    2^r * Trials.count (fun t : Fin r → ι → Bool => ∀ i, (test A B C (t i)).value) ≤
      Fintype.card (Fin r → ι → Bool) := by
  have nz : ∃ j, (A*B-C).col j ≠ 0 := by
    by_contra bad
    apply h
    apply sub_eq_zero.mp
    ext i j
    have e : (A*B-C).col j = 0 := by_contra fun ne => bad ⟨j,ne⟩
    exact congrFun e i
  obtain ⟨j,hj⟩ := nz
  apply Trials.amplify (fun x => (test A B C x).value)
  apply Trials.pair_bound _ _ (flip_twice j)
  intro x hx hx'
  exact separated _ _ hj x ((test_spec A B C x).1.mp hx) ((test_spec A B C _).1.mp hx')

end Freivalds
end AlgorithmAnalysis
