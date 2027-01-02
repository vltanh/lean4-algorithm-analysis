module
public import AlgorithmAnalysis.Arithmetic.Euclid
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! Affine floor sums by Euclidean reduction. Inputs a,b are signed.
Charge one reduction round, including the final empty row test. -/
@[expose] public section
namespace AlgorithmAnalysis.FloorSum
open Finset Measured

def grid (n m a b : ℕ) := ∑ i ∈ range n, (a*i+b)/m

private theorem quotient (y m n : ℕ) (hm : 0 < m) (h : y/m ≤ n) :
    y/m = ∑ i ∈ range n, if (i+1)*m ≤ y then 1 else 0 := by
  have e : (range n).filter (fun i => (i+1)*m ≤ y) = range (y/m) := by
    ext i
    simp only [mem_filter, mem_range, ← Nat.le_div_iff_mul_le hm]
    omega
  rw [← sum_filter,e]
  simp

/-- Count the same lattice points in the two orientations. -/
theorem reciprocity (n m a b : ℕ) (hm : 0 < m) (hb : b < m) :
    grid n m a b = grid ((a*n+b)/m) a m ((a*n+b)%m) := by
  by_cases az : a = 0
  · simp [grid,az,Nat.div_eq_of_lt hb]
  let q := (a*n+b)/m
  let r := (a*n+b)%m
  have eq : r+m*q = a*n+b := Nat.mod_add_div _ _
  have row (i : ℕ) (hi : i ∈ range n) :
      (a*i+b)/m = ∑ j ∈ range q, if (j+1)*m ≤ a*i+b then 1 else 0 := by
    apply quotient _ _ _ hm
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a
      (mem_range.mp hi).le) b)
  have col (j : ℕ) (hj : j ∈ range q) :
      (m*j+r)/a = ∑ i ∈ range n, if (i+1)*a ≤ m*j+r then 1 else 0 := by
    apply quotient _ _ _ (Nat.pos_of_ne_zero az)
    have h := Nat.mul_le_mul_left m (show j+1 ≤ q from mem_range.mp hj)
    rw [Nat.mul_succ] at h
    apply Nat.div_le_of_le_mul
    omega
  unfold grid
  rw [sum_congr rfl row,sum_congr rfl col]
  rw [sum_comm,← sum_range_reflect _ q]
  apply sum_congr rfl
  intro j hj
  rw [← sum_range_reflect _ n]
  apply sum_congr rfl
  intro i hi
  have hj := mem_range.mp hj
  have hi := mem_range.mp hi
  have u := congrArg (m*·) (show (q-1-j+1)+j=q by omega)
  have v := congrArg (a*·) (show (n-1-i)+(i+1)=n by omega)
  rw [Nat.mul_add] at u v
  rw [Nat.mul_comm (q-1-j+1) m,Nat.mul_comm (i+1) a]
  split <;> split <;> omega

def total (n m : ℕ) (a b : ℤ) := ∑ i ∈ range n, (a*i+b)/(m:ℤ)
def residue (m : ℕ) (x : ℤ) := (x%(m:ℤ)).toNat
def whole (n m : ℕ) (a b : ℤ) :=
  (a/(m:ℤ)) * (↑(n*(n-1)/2) : ℤ) + (b/(m:ℤ))*n

theorem residue_lt {m : ℕ} (hm : 0 < m) (x : ℤ) : residue m x < m := by
  have := Int.emod_lt_of_pos x (show 0 < (m:ℤ) by omega)
  unfold residue
  omega

@[simp] theorem residue_nat (m x : ℕ) : residue m x = x%m := by
  rw [residue,← Int.natCast_emod,Int.toNat_natCast]

theorem peel (n m : ℕ) (hm : 0 < m) (a b : ℤ) :
    total n m a b = whole n m a b + grid n m (residue m a) (residue m b) := by
  have nz : (m:ℤ) ≠ 0 := by omega
  have term (i : ℕ) :
      (a*i+b)/(m:ℤ) = (a/(m:ℤ))*i + b/(m:ℤ) +
        (↑((residue m a*i+residue m b)/m) : ℤ) := by
    have e : a*i+b = (a%(m:ℤ)*i+b%(m:ℤ)) + (m:ℤ)*(a/(m:ℤ)*i+b/(m:ℤ)) := by
      calc
        _ = (a%(m:ℤ)+(m:ℤ)*(a/(m:ℤ)))*i + (b%(m:ℤ)+(m:ℤ)*(b/(m:ℤ))) := by
          rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
        _ = _ := by ring
    rw [e,Int.add_mul_ediv_left _ _ nz,Int.natCast_ediv,Nat.cast_add,Nat.cast_mul,
      residue,residue,Int.toNat_of_nonneg (Int.emod_nonneg _ nz),
      Int.toNat_of_nonneg (Int.emod_nonneg _ nz),add_comm]
  unfold total whole grid
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_range_id,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_sum,mul_comm (n:ℤ)]

theorem grid_cast (n m a b : ℕ) :
    (grid n m a b : ℤ) = total n m a b := by
  simp [grid,total,Int.natCast_ediv]

inductive Event | round

def compute (n m : ℕ) (a b : ℤ) : Measured Event ℤ :=
  if h : 0 < m then
    let u := residue m a
    let y := u*n + residue m b
    let q := y/m
    if q = 0 then tick Event (whole n m a b)
    else
      let z := compute q u m (↑(y%m : ℕ) : ℤ)
      ⟨whole n m a b + z.value,1 + z.cost⟩
  else .pure 0
termination_by m
decreasing_by exact residue_lt h _

def limit (m : ℕ) (a : ℤ) := 1 + (Euclid.compute m (residue m a)).cost

theorem compute_spec (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    let z := compute n m a b
    z.value = total n m a b ∧ z.cost ≤ limit m a ∧ (m ≤ n → z.cost = limit m a) := by
  let u := residue m a
  let v := residue m b
  let y := u*n+v
  let q := y/m
  let r : ℤ := ↑(y%m : ℕ)
  have hv : v < m := residue_lt hm b
  have le (hn : m ≤ n) : u ≤ q := (Nat.le_div_iff_mul_le hm).mpr
    ((Nat.mul_le_mul_left u hn).trans (Nat.le_add_right _ _))
  have e : total n m a b = whole n m a b + total q u m r := by
    rw [peel n m hm,reciprocity _ _ _ _ hm hv,grid_cast]
  rw [compute,dite_eq_left hm]
  change
    let z := if q = 0 then tick Event (whole n m a b) else
      (⟨whole n m a b + (compute q u m r).value,1+(compute q u m r).cost⟩ : Measured Event ℤ)
    z.value = total n m a b ∧ z.cost ≤ 1+(Euclid.compute m u).cost ∧
      (m ≤ n → z.cost = 1+(Euclid.compute m u).cost)
  split
  next stop =>
    rw [stop] at e
    simp only [total,range_zero,sum_empty,add_zero] at e
    refine ⟨e.symm,by simp [tick],?_⟩
    intro hn
    have hz : u = 0 := by have := le hn; omega
    simp [hz,tick]
  next go =>
    have pos : 0 < u := by
      by_contra bad
      have z : u = 0 := by omega
      exact go (by simp [q,y,z,Nat.div_eq_of_lt hv])
    obtain ⟨val,cost,attain⟩ := compute_spec q u m r pos
    rw [Euclid.step pos]
    simp only [limit,residue_nat] at cost attain
    exact ⟨by dsimp only; rw [e,val], Nat.add_le_add_left cost 1,
      fun hn => congrArg (1+·) (attain (le hn))⟩
termination_by m
decreasing_by exact residue_lt hm _

theorem sharp (m : ℕ) (a b : ℤ) (hm : 0 < m) :
    (∀ n, (compute n m a b).cost ≤ limit m a) ∧
    (∀ n ≥ m, (compute n m a b).cost = limit m a) ∧ limit m a ≤ 2 * Nat.log 2 m + 1 := by
  refine ⟨fun n => (compute_spec n m a b hm).2.1,fun n => (compute_spec n m a b hm).2.2,?_⟩
  have lt := residue_lt hm a
  unfold limit
  by_cases z : residue m a = 0
  · simp [z]
  have bound := (Euclid.threshold m (residue m a) (Nat.pos_of_ne_zero z)).2 lt
  have growth := Euclid.fib_growth ((Euclid.compute m (residue m a)).cost+1)
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) (growth.trans bound)
  omega

/-- A sharp threshold on the modulus, independent of the intercept. -/
theorem threshold (n m : ℕ) (a b : ℤ) (hm : 0 < m) :
    Nat.fib ((compute n m a b).cost+1) ≤ m := by
  have le := (compute_spec n m a b hm).2.1
  apply (Nat.fib_mono (Nat.add_le_add_right le 1)).trans
  unfold limit
  by_cases z : residue m a = 0
  · simp [z]; omega
  rw [Nat.add_comm 1]
  exact (Euclid.threshold _ _ (Nat.pos_of_ne_zero z)).2 (residue_lt hm _)

theorem consecutive (k n : ℕ) (b : ℤ) (hn : Nat.fib (k+3) ≤ n) :
    (compute n (Nat.fib (k+3)) (Nat.fib (k+2)) b).cost = k+2 := by
  have pos : 0 < Nat.fib (k+3) := Nat.fib_pos.mpr (by omega)
  have lt : Nat.fib (k+2) < Nat.fib (k+3) := Nat.fib_lt_fib_succ (by omega)
  rw [(compute_spec _ _ _ _ pos).2.2 hn,limit,residue_nat,Nat.mod_eq_of_lt lt,
    Euclid.consecutive]
  omega

/-- Shift an arbitrary integer interval [l,r) to the origin. -/
def interval (l r : ℤ) (m : ℕ) (a b : ℤ) :=
  compute (r-l).toNat m a (a*l+b)

theorem interval_spec (l r : ℤ) (m : ℕ) (a b : ℤ) (hm : 0 < m) :
    (interval l r m a b).value =
      ∑ i ∈ range (r-l).toNat, (a*(l+i)+b)/(m:ℤ) ∧
    (interval l r m a b).cost ≤ limit m a ∧
    ((m:ℤ) ≤ r-l → (interval l r m a b).cost = limit m a) := by
  obtain ⟨v,c,t⟩ := compute_spec (r-l).toNat m a (a*l+b) hm
  refine ⟨v.trans ?_,c,fun h => t (by omega)⟩
  apply sum_congr rfl
  intro i _
  congr 1
  ring

end AlgorithmAnalysis.FloorSum
