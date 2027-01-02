module
public import Mathlib.Data.Fintype.Sum
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Core.Threshold
public import Mathlib.Tactic.DeriveFintype

/-!
# Optimization by a measured monotone decision procedure

The answer at the upper endpoint must be known to be feasible when
using `minimum`. That endpoint is never queried. The counters record
calls and the total internal work of the decision procedures separately.
-/

@[expose] public section
namespace AlgorithmAnalysis.Boundary

inductive Meter (unit : Type) | calls | work
  deriving DecidableEq, Fintype

variable {u : Type}

def meter (x : Measured u Bool) : Joint (Meter u) Bool :=
  ⟨x.value,fun | .calls => 1 | .work => x.cost⟩

def priced (p : ℕ → Measured u Bool) (s : ℕ) : ℕ → Joint (Meter u) ℕ
  | 0 => .pure s
  | n+1 =>
    (meter (p (s+n/2))).bind fun ok =>
      if ok then priced p s (n/2) else priced p (s+n/2+1) (n-n/2)
termination_by n => n
decreasing_by all_goals omega

variable {p : ℕ → Measured u Bool}

theorem priced_run (p : ℕ → Measured u Bool) (s n : ℕ) (c : ℕ)
    (limit : ∀ i, s ≤ i → i < s + n → (p i).cost ≤ c) :
    let z := priced p s n
    let h := binary (fun i => (p i).value) s n
    z.value = h.value ∧ z.cost .calls = h.cost ∧ z.cost .work ≤ z.cost .calls * c := by
  rw [← binaryTree_run]
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [priced,Joint.pure,binaryTree,Tree.run,Measured.pure]
    | succ n =>
      have cap := limit (s+n/2) (by omega) (by omega)
      cases h : (p (s+n/2)).value with
      | true =>
        obtain ⟨v,k,w⟩ := ih (n/2) (by omega) s (by intros; apply limit <;> omega)
        simp only [priced,binaryTree,Tree.run,meter,Joint.bind,Measured.bind,h,ite_true,
          Pi.add_apply,Nat.add_mul,Nat.one_mul]
        exact ⟨v,congrArg (1+·) k,Nat.add_le_add cap w⟩
      | false =>
        obtain ⟨v,k,w⟩ := ih (n-n/2) (by omega) (s+n/2+1) (by intros; apply limit <;> omega)
        simp only [priced,binaryTree,Tree.run,meter,Joint.bind,Measured.bind,h,Bool.false_eq_true,
          ite_false,Pi.add_apply,Nat.add_mul,Nat.one_mul]
        exact ⟨v,congrArg (1+·) k,Nat.add_le_add cap w⟩

theorem priced_spec (p : ℕ → Measured u Bool) (s n c : ℕ)
    (limit : ∀ i, s ≤ i → i < s + n → (p i).cost ≤ c)
    (h : Monotone (fun i => (p i).value)) :
    let z := priced p s n
    First (fun i => (p i).value) s n z.value ∧ z.cost .calls ≤ Nat.clog 2 (n+1) ∧
      z.cost .work ≤ z.cost .calls * c := by
  obtain ⟨v,k,w⟩ := priced_run p s n c limit
  obtain ⟨b,spec⟩ := binary_spec h s n
  exact ⟨v.symm ▸ spec,k.symm ▸ b,w⟩

theorem minimum (p : ℕ → Measured u Bool) (P : ℕ → Prop)
    (ok : ∀ i, (p i).value = true ↔ P i)
    (mono : ∀ i j, i ≤ j → P i → P j) (n c : ℕ)
    (endpoint : P n) (limit : ∀ i < n, (p i).cost ≤ c) :
    let z := priced p 0 n
    (∀ i, P i ↔ z.value ≤ i) ∧ z.cost .calls ≤ Nat.clog 2 (n+1) ∧
      z.cost .work ≤ z.cost .calls * c := by
  have m : Monotone (fun i => (p i).value) := fun i j h =>
    Bool.le_iff_imp.mpr fun yes => (ok j).mpr (mono i j h ((ok i).mp yes))
  obtain ⟨⟨_,le,lower,hit⟩,k,w⟩ := priced_spec p 0 n c (by simpa using limit) m
  refine ⟨fun i => ⟨?_,?_⟩,k,w⟩
  · intro valid
    exact le_of_not_gt fun lt => Bool.eq_false_iff.mp (lower i (Nat.zero_le _) lt) ((ok i).mpr valid)
  · intro le'
    apply mono _ i le'
    rcases lt_or_eq_of_le le with h | h
    · exact (ok _).mp (hit h)
    · simpa [h] using endpoint

theorem exact_work (p : ℕ → Measured u Bool) (c : ℕ) (h : ∀ i, (p i).cost = c)
    (s n : ℕ) : (priced p s n).cost .work = (priced p s n).cost .calls * c := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [priced, Joint.pure]
    | succ n =>
      cases e : (p (s+n/2)).value <;>
        simp only [priced, Joint.bind, meter, e, Bool.false_eq_true, ite_false, ite_true,
          Pi.add_apply,h,Nat.add_mul,Nat.one_mul] <;> congr 1 <;> apply ih <;> omega

end AlgorithmAnalysis.Boundary
