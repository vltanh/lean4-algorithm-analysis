module
public import AlgorithmAnalysis.Arithmetic.Power
public import AlgorithmAnalysis.Core.Parametric
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Integer roots by monotone search
The power predicate uses binary powering. The exact number of products
per probe is independent of the candidate base.
-/
@[expose] public section
namespace AlgorithmAnalysis.Roots
open Boundary

def test (a k x : ℕ) := (Power.binary (x+1) k).map fun v => decide (a < v)
def root (a k : ℕ) := priced (test a k) 0 a

theorem count (a k : ℕ) :
    (root a k).cost .work = (root a k).cost .calls * Power.products k :=
  exact_work (test a k) _ (fun x => (Power.binary_spec (x+1) k).2) _ _

theorem spec (a k : ℕ) (hk : k ≠ 0) :
    let z := root a k
    z.value ^ k ≤ a ∧ a < (z.value+1) ^ k ∧
    z.cost .calls ≤ Nat.clog 2 (a+1) ∧ z.cost .work = z.cost .calls * Power.products k := by
  have dec : ∀ i, (test a k i).value = true ↔ a < (i+1)^k := by
    intro i
    simp only [test,Measured.map,(Power.binary_spec (i+1) k).1,decide_eq_true_eq]
  have ⟨ans,le,_⟩ := minimum (test a k) (fun i => a < (i+1)^k) dec
    (fun i j ij hi => Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_left (Nat.succ_le_succ ij) k))
    a (Power.products k) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow hk _))
    (fun i _ => (Power.binary_spec (i+1) k).2.le)
  refine ⟨?_,(ans _).mpr le_rfl,le,count a k⟩
  generalize e : (root a k).value = r
  cases r with
  | zero => simp [Nat.zero_pow (Nat.pos_of_ne_zero hk)]
  | succ r =>
    apply Nat.le_of_not_lt
    intro lt
    have := (ans r).mp lt
    unfold root at e
    omega

end AlgorithmAnalysis.Roots
