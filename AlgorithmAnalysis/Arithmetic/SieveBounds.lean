module
public import AlgorithmAnalysis.Arithmetic.Sieve
public import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dyadic bounds on the cost of sieving

Every prime in $(m,2m]$ divides the central binomial coefficient.
For $m=2^k$ their combined contribution to the sieve is at most
$2n/k$. Grouping the exponents themselves into dyadic blocks gives
an iterated logarithm without asymptotic estimates for prime density.
-/

@[expose] public section
namespace AlgorithmAnalysis.Sieve
open Finset Measured

def band (k : ℕ) := Ico (2^k+1 : ℕ) (2^(k+1)+1)

theorem primes_in_band (k : ℕ) :
    k * #{p ∈ band k | p.Prime} ≤ 2 * 2^k := by
  let m := 2^k
  have eq : band k = Ico (m+1) (m+m+1) := by simp only [band,m,Nat.pow_succ,Nat.mul_two]
  rw [eq, Nat.two_mul, ← Nat.pow_le_pow_iff_right (by decide : 1 < 2),pow_mul]
  have h := primorial_add_le (le_refl m)
  rw [primorial_add] at h
  refine le_trans ?_ ((Nat.le_of_mul_le_mul_left h (primorial_pos _)).trans
    (Nat.choose_le_two_pow _ _))
  rw [← prod_const]
  exact prod_le_prod fun p hp => Nat.le_of_succ_le (mem_Ico.mp (mem_filter.mp hp).1).1

theorem band_cost (n k : ℕ) :
    k * (∑ p ∈ band k, charge 0 n p) ≤ 2*n := by
  have e : (∑ p ∈ band k, charge 0 n p) =
      ∑ p ∈ band k with p.Prime, writes 0 n p := by simp only [sum_filter,charge]
  have each : ∀ p ∈ (band k).filter Nat.Prime, writes 0 n p ≤ n / 2^k := by
    intro p hp
    have h := (mem_Ico.mp (mem_filter.mp hp).1).1
    have hp := (mem_filter.mp hp).2.two_le
    exact le_trans (by have := Nat.zero_le (n/p); unfold writes first; omega : writes 0 n p ≤ n / p)
      (Nat.div_le_div_left (by omega) (Nat.two_pow_pos _))
  rw [e]
  have h := sum_le_card_nsmul _ _ _ each
  rw [smul_eq_mul] at h
  refine (Nat.mul_le_mul_left k h).trans ?_
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ (primes_in_band k)).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

def subtotal (n k : ℕ) := ∑ p ∈ Ico 2 (2^k+1), charge 0 n p

theorem subtotal_step (n m : ℕ) (hm : 0 < m) :
    subtotal n (2*m) ≤ subtotal n m + 2*n := by
  have block (i : ℕ) :
      subtotal n (m+i) ≤ subtotal n m + i * (2*n/m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : subtotal n (m+(i+1)) =
          subtotal n (m+i) + ∑ p ∈ band (m+i), charge 0 n p := by
        exact (sum_Ico_consecutive _ (by have := Nat.two_pow_pos (m+i); omega)
          (by rw [← Nat.add_assoc m i, pow_succ]; omega)).symm
      have le : (∑ p ∈ band (m+i), charge 0 n p) ≤ 2*n/m := by
        rw [Nat.le_div_iff_mul_le hm,Nat.mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.le_add_right m i)).trans (band_cost n _)
      rw [e,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add ih le
  rw [Nat.two_mul]
  exact (block m).trans (Nat.add_le_add_left (Nat.mul_div_le _ _) _)

theorem subtotal_bound (n j : ℕ) :
    subtotal n (2^j) ≤ n + 2*n*j := by
  induction j with
  | zero =>
    have eq : Ico (2:ℕ) (2^(2^0)+1) = {2} := by decide
    simp only [subtotal,eq,sum_singleton,charge,writes,first]
    split <;> omega
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_succ]
    have := subtotal_step n _ (Nat.two_pow_pos j)
    omega

theorem marks_bound (n : ℕ) :
    (build n).cost ≤ n + 2*n*Nat.clog 2 (Nat.clog 2 n) := by
  rw [(build_spec n).2]
  refine le_trans ?_ (subtotal_bound n _)
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 n))
  have := Nat.sqrt_le_self n
  have := Nat.two_pow_pos (2^Nat.clog 2 (Nat.clog 2 n))
  exact sum_le_sum_of_subset (Ico_subset_Ico (le_refl _) (by omega))

inductive Event | initialize | test | mark

/-- Allocate the zero cells and charge one test per sieving candidate. -/
def full (n : ℕ) :=
  (pay Event (n+1)).bind fun _ => (pay Event (n.sqrt-1)).bind fun _ =>
    (build n).reprice Event 1

theorem full_spec (n : ℕ) :
    (∀ x, 2 ≤ x → x ≤ n → read (full n).value 0 x = x.minFac) ∧
    (full n).cost = n+1 + (n.sqrt-1) + ∑ p ∈ Ico 2 (n.sqrt-1+2), charge 0 n p ∧
    (full n).cost ≤ 3*n+1 + 2*n*Nat.clog 2 (Nat.clog 2 n) := by
  obtain ⟨h,c⟩ := build_spec n
  have := marks_bound n
  have := Nat.sqrt_le_self n
  simp only [full,Measured.bind,pay,reprice,Nat.one_mul]
  exact ⟨h,by omega,by omega⟩

/-- The segment receives its prime lookup as an argument. -/
def block (lo hi k : ℕ) (primes : ℕ → Bool) :=
  (pay Event (hi+1-lo)).bind fun _ => (pay Event k).bind fun _ =>
    (segment lo hi k primes).reprice Event 1

theorem block_spec (lo hi k : ℕ) (limit : hi < (k+2)^2)
    (primes : ℕ → Bool) (ok : ∀ p, 2 ≤ p → p < k+2 → (primes p = true ↔ p.Prime)) :
    let z := block lo hi k primes
    z.value.size = hi+1-lo ∧
    (∀ x, lo ≤ x → x ≤ hi → 2 ≤ x → read z.value lo x = x.minFac) ∧
    z.cost = hi+1-lo + k + ∑ p ∈ Ico 2 (k+2), charge lo hi p := by
  obtain ⟨s,v,c⟩ := segment_spec lo hi k limit primes ok
  exact ⟨s,v,by simp [block,Measured.bind,pay,reprice,c,Nat.add_assoc]⟩

end AlgorithmAnalysis.Sieve
