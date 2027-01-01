module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The uniform-pivot comparison law on distinct keys. The same
expectation program accepts a rational statistic of the realized
comparison count. A sequence of small ranks supplies a large-cost
witness with probability bounded away from zero as the input grows. -/

@[expose] public section
namespace AlgorithmAnalysis.QuickTail
open Finset

def child (n k i : ℕ) :=
  if i < k then (n-i,k-i-1) else if k < i then (i,k) else (0,0)

/-- Fuel n suffices as every surviving child is strictly smaller.
Ranks start at zero. Returning a hit incurs no further comparisons. -/
def law : ℕ → ℕ → ℕ → (ℕ → ℚ) → ℚ
  | 0,_,_,f => f 0
  | _+1,0,_,f => f 0
  | b+1,n+1,k,f =>
    (∑ i ∈ range (n+1), law b (child n k i).1 (child n k i).2 (fun c => f (n+c))) /
      ((n : ℚ)+1)

theorem next (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    (child n k i).1 ≤ n ∧ (child n k i).2 ≤ (child n k i).1 := by
  unfold child
  split_ifs <;> simp only <;> omega

theorem triangle (n : ℕ) :
    2 * ∑ i ∈ range n, (i:ℚ) = (n:ℚ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem shrink (n k : ℕ) (hk : k ≤ n+1) :
    4 * ∑ i ∈ range (n+1), ((child n k i).1:ℚ) ≤ 3*((n:ℚ)+1)^2 := by
  let t := n+1-k
  have eq : k+t = n+1 := by unfold t; omega
  have ex : (k:ℚ)+t = n+1 := by exact_mod_cast eq
  have l : ∑ i ∈ range k, ((child n k i).1:ℚ) =
      (k:ℚ)*n - ∑ i ∈ range k, (i:ℚ) := by
    have e : (k:ℚ)*n = ∑ _i ∈ range k, (n:ℚ) := by simp
    rw [e,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    simp [child,h,Nat.cast_sub (show i ≤ n by omega)]
  have u : ∑ i ∈ range t, ((child n k (k+i)).1:ℚ) ≤
      (t:ℚ)*k + ∑ i ∈ range t, (i:ℚ) := by
    have e : (t:ℚ)*k = ∑ _i ∈ range t, (k:ℚ) := by simp
    rw [e,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold child
    split_ifs <;> simp <;> (first | omega | positivity)
  rw [← eq,sum_range_add,l]
  have at' := triangle t
  have ak := triangle k
  rw [show (t:ℚ) = n+1-k by linarith] at at' u
  nlinarith [sq_nonneg ((n:ℚ)+1-2*k)]

theorem expected (b n k : ℕ) (hk : k ≤ n) (a : ℕ) :
    law b n k (fun c => ((a+c:ℕ):ℚ)) ≤ a+4*(n:ℚ) := by
  induction b generalizing n k a with
  | zero => simp [law]
  | succ b ih =>
    cases n with
    | zero => simp [law]
    | succ n =>
      rw [law,div_le_iff₀ (by positivity)]
      have u := shrink n k hk
      have v (i : ℕ) (hi : i ∈ range (n+1)) :=
        ih (child n k i).1 (child n k i).2 (by
          unfold child; split_ifs <;> simp only <;> omega) (a+n)
      simp only [Nat.add_assoc,Nat.cast_add] at v ⊢
      refine (sum_le_sum v).trans ?_
      rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
      rw [Nat.cast_one]
      nlinarith


theorem floor_law (b n k : ℕ) (f : ℕ → ℚ) (d : ℚ) (h : ∀ x, d ≤ f x) :
    d ≤ law b n k f := by
  induction b generalizing n k f with
  | zero => exact h 0
  | succ b ih =>
    cases n with
    | zero => exact h 0
    | succ n =>
      rw [law,le_div_iff₀ (by positivity)]
      have e : d*((n:ℚ)+1) = ∑ _i ∈ range (n+1), d := by simp [mul_comm]
      rw [e]
      exact sum_le_sum fun i _ => ih _ _ _ (fun x => h _)

theorem streak (j m z b n k : ℕ) (p : ℚ) (f : ℕ → ℚ)
    (pm : 0 < m) (pn : 0 ≤ p) (chance : p*n ≤ m)
    (room : j ≤ b) (size : z+j*m ≤ n) (rank : j*m ≤ k)
    (nn : ∀ c, 0 ≤ f c) (event : ∀ c, j*z ≤ c → 1 ≤ f c) :
    p^j ≤ law b n k f := by
  induction j generalizing b n k f with
  | zero =>
    rw [pow_zero]
    exact floor_law _ _ _ _ _ fun c => event c (by simp)
  | succ j ih =>
    rw [Nat.succ_mul] at size rank event
    cases b with
    | zero => omega
    | succ b =>
      cases n with
      | zero => omega
      | succ n =>
        rw [law,le_div_iff₀ (by positivity)]
        have h (i : ℕ) (hi : i ∈ range m) :
            p^j ≤ law b (child n k i).1 (child n k i).2 (fun c => f (n+c)) := by
          have lt := mem_range.mp hi
          simp only [child,ite_eq_left (show i < k by omega)]
          have u : p*(↑(n-i):ℚ) ≤ p*↑(n+1 : ℕ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (show n-i ≤ n+1 by omega)) pn
          exact ih _ _ _ _ (u.trans chance) (by omega) (by omega) (by omega)
            (fun _ => nn _) (fun c a => event _ (by omega))
        have e : p^(j+1)*((n:ℚ)+1) ≤ ∑ _i ∈ range m, p^j := by
          simp only [sum_const,card_range,nsmul_eq_mul,pow_succ]
          rw [mul_assoc,mul_comm (m:ℚ)]
          exact mul_le_mul_of_nonneg_left (by simpa using chance) (pow_nonneg pn j)
        exact (e.trans (sum_le_sum h)).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (show m ≤ n+1 by omega)) (fun _ _ _ =>
            floor_law _ _ _ _ _ fun _ => nn _))

def tail (n k T : ℕ) := law n n k fun c => if T < c then 1 else 0

/-- The lower bound holds for every sufficiently large n, without
assuming convergence of the normalized comparison distribution. -/
theorem median (C n : ℕ) (large : 4*(3*C+1) ≤ n) :
    law n n (n/2) (fun c => (c:ℚ)) ≤ 4*n ∧
    (1 / (4*((3:ℚ)*C+1)))^(3*C+1) ≤ tail n (n/2) (C*n) := by
  constructor
  · simpa using expected n n (n/2) (by omega) 0
  let j := 3*C+1
  let m := n/(2*j)
  have lj : 4*j ≤ n := large
  have nj : 0 < j := by unfold j; omega
  have d : 2*j*m ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have r : n < 2*j*m+2*j := by
    have a := Nat.div_add_mod n (2*j)
    have b := Nat.mod_lt n (show 0 < 2*j by omega)
    unfold m; omega
  have q : n ≤ 4*j*m := by
    rw [show 4*j*m=2*(2*j*m) by ring]
    omega
  have price : 1 / (4*((3:ℚ)*C+1))*n ≤ (m : ℚ) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm (m:ℚ)]
    unfold j at q
    exact_mod_cast q
  have win : C*n < j*(n/2) := by
    unfold j
    have z : n ≤ 3*(n/2) := by omega
    rw [Nat.add_mul, one_mul, mul_comm 3 C, mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C z) (by omega)
  have mid : j*m ≤ n/2 := by rw [mul_assoc] at d; omega
  have pm : 0 < m := Nat.div_pos (by omega) (by omega)
  exact streak j m (n/2) n n (n/2) _ _ pm (by positivity) price (by omega)
    (by omega) mid (fun _ => by split <;> simp)
    (fun c h => by simp [win.trans_le h])

end AlgorithmAnalysis.QuickTail
