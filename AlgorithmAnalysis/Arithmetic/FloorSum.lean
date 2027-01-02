module
public import AlgorithmAnalysis.Arithmetic.Euclid
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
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

variable {n m u v d : ℕ}

/-- One of the n residues lies in the last d slots modulo m. -/
def Hit (n m u v d : ℕ) : Prop := ∃ i < n, m ≤ (u*i+v)%m + d

private theorem next_multiple {x : ℕ} (hm : 0 < m) :
    m ≤ x%m + d ↔ ∃ j, x < m*j ∧ m*j ≤ x+d := by
  have eq := Nat.div_add_mod x m
  constructor
  · intro h
    exact ⟨x/m+1, Nat.lt_mul_div_succ _ hm, by rw [Nat.mul_succ]; omega⟩
  · rintro ⟨j,hj,le⟩
    have lt := (Nat.div_lt_iff_lt_mul hm).mpr (show x < j*m by rwa [Nat.mul_comm])
    have bound := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at bound
    omega

/-- A term within d steps below a multiple of m maps to a term at the
same distance below a multiple of u in the reflected rectangle. -/
private theorem hit_step (hm : 0 < m) (hu : 0 < u) (hv : v < m) (hd : d ≤ u) :
    Hit n m u v d ↔ Hit ((u*n+v)/m) u m ((u*n+v)%m) d := by
  let q := (u*n+v)/m
  let t := (u*n+v)%m
  have eq : m*q+t = u*n+v := Nat.div_add_mod _ _
  change Hit n m u v d ↔ Hit q u m t d
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨j,lo,up⟩ := (next_multiple hm).mp h
    have step := Nat.mul_le_mul_left u hi
    rw [Nat.mul_succ] at step
    have jq : j ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
    have pos : 0 < j := by
      by_contra! bad
      simp [show j = 0 by omega] at lo
    refine ⟨q-j, by omega, (next_multiple hu).mpr ⟨n-i, ?_⟩⟩
    rw [Nat.mul_sub, Nat.mul_sub]
    have := Nat.mul_le_mul_left m jq
    omega
  · rintro ⟨i,hi,h⟩
    obtain ⟨j,lo,up⟩ := (next_multiple hu).mp h
    have step := Nat.mul_le_mul_left m hi
    rw [Nat.mul_succ] at step
    have jn : j ≤ n := by
      by_contra! bad
      have tmp := Nat.mul_le_mul_left u bad
      rw [Nat.mul_succ] at tmp
      omega
    have pos : 0 < j := by
      by_contra! bad
      simp [show j = 0 by omega] at lo
    refine ⟨n-j, by omega, (next_multiple hm).mpr ⟨q-i, ?_⟩⟩
    rw [Nat.mul_sub, Nat.mul_sub]
    have := Nat.mul_le_mul_left u jn
    omega

private theorem hit_normalize (n m u v d : ℕ) :
    Hit n m (u%m) (v%m) d ↔ Hit n m u v d := by
  unfold Hit
  simp only [Nat.add_mod_mod]
  apply exists_congr
  intro i
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]

private theorem full_iff_hit (n m : ℕ) (a b : ℤ) (hm : 0 < m) (hn : 0 < n) :
    (compute n m a b).cost = limit m a ↔
      Hit n m (residue m a) (residue m b) (m.gcd (residue m a)) := by
  let u := residue m a
  let v := residue m b
  let y := u*n+v
  have hv : v < m := residue_lt hm b
  rw [compute,dite_eq_left hm]
  change (if y/m = 0 then tick Event (whole n m a b) else
    (⟨whole n m a b + (compute (y/m) u m (y%m : ℕ)).value,
      1 + (compute (y/m) u m (y%m : ℕ)).cost⟩ : Measured Event ℤ)).cost =
      1 + (Euclid.compute m u).cost ↔ Hit n m u v (m.gcd u)
  by_cases z : u = 0
  · have done : y/m = 0 := Nat.div_eq_of_lt (by simpa [y,z] using hv)
    rw [ite_eq_left done, z, Nat.gcd_zero_right]
    rw [Euclid.stop]
    exact iff_of_true rfl ⟨0,hn,by omega⟩
  have hu := Nat.pos_of_ne_zero z
  have hd := Nat.le_of_dvd hu (Nat.gcd_dvd_right m u)
  rw [hit_step hm hu hv hd, Euclid.step hu]
  split
  next stop =>
    change 1 = 1+(1+_) ↔ Hit (y/m) u m (y%m) _
    rw [stop]
    simp [Hit]
  next go =>
    have ih := full_iff_hit (y/m) u m (y%m : ℕ) hu (Nat.pos_of_ne_zero go)
    have gcd : u.gcd (m%u) = m.gcd u := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    rw [limit,residue_nat,residue_nat,gcd,hit_normalize] at ih
    exact (Nat.add_left_cancel_iff (n:=1)).trans ih
termination_by m
decreasing_by exact residue_lt hm _

/-- A nonzero reduced slope follows every Euclidean step precisely when
one term falls in the final block of residues of width gcd(m,u). -/
theorem longest_iff (n m : ℕ) (a b : ℤ) (hm : 0 < m) (hu : residue m a ≠ 0) :
    (compute n m a b).cost = limit m a ↔
      Hit n m (residue m a) (residue m b) (m.gcd (residue m a)) := by
  by_cases z : n = 0
  · have hv := Nat.div_eq_of_lt (residue_lt hm b)
    simp [z,compute,hm,limit,Euclid.step (Nat.pos_of_ne_zero hu),hv,tick,Hit]
  exact full_iff_hit _ _ _ _ hm (Nat.pos_of_ne_zero z)

/-- Translating the intercept permutes the residues. -/
private theorem hits_at (x : ℕ) (hm : 0 < m) (le : d ≤ m) :
    (∑ b ∈ range m, if m ≤ (x+b)%m+d then 1 else 0) = d := by
  have hi := Nat.mod_lt x hm
  have h : #{b ∈ range m | m ≤ (x+b)%m+d} = #(Ico (m-d) m) := by
    apply card_bij (fun b _ => (x+b)%m)
    · intro b hb
      have := (mem_filter.mp hb).2
      exact mem_Ico.mpr ⟨by omega,Nat.mod_lt _ hm⟩
    · intro b hb c hc eq
      exact (Nat.ModEq.add_left_cancel' x eq).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hb).1) (mem_range.mp (mem_filter.mp hc).1)
    · intro i mem
      obtain ⟨l,r⟩ := mem_Ico.mp mem
      have eq : (x + (i + m - x%m)%m)%m = i := by
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod x m, Nat.add_sub_of_le (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt r]
      exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),by rw [eq]; omega⟩,eq⟩
  rw [sum_boole, h, Nat.card_Ico, Nat.cast_id]
  omega

/-- Within one period the qualifying residue occurs at most once.
All residues for a fixed intercept are equal modulo the gcd. -/
private theorem hit_unique {i j : ℕ} (hm : 0 < m)
    (hi : i < m / m.gcd u) (hj : j < m / m.gcd u)
    (a : m ≤ (u*i+v)%m + m.gcd u) (b : m ≤ (u*j+v)%m + m.gcd u) : i = j := by
  have rem (k : ℕ) : (u*k+v)%m ≡ v [MOD m.gcd u] := by
    have z : u*k ≡ 0 [MOD m.gcd u] := Nat.modEq_zero_iff_dvd.mpr
      ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right _ _))
    simpa using ((Nat.mod_modEq (u*k+v) m).of_dvd (Nat.gcd_dvd_left m u)).trans (z.add_right v)
  have e : (u*i+v)%m = (u*j+v)%m := by
    apply ((rem i).trans (rem j).symm).eq_of_abs_lt
    have := Nat.mod_lt (u*i+v) hm
    have := Nat.mod_lt (u*j+v) hm
    rw [abs_lt]
    omega
  exact ((Nat.ModEq.add_right_cancel' v e).cancel_left_div_gcd hm).eq_of_lt_of_lt hi hj

variable {a : ℤ}

/-- Intercepts modulo m for which every possible round is executed. -/
def longest (n m : ℕ) (a : ℤ) :=
  (range m).filter fun (b : ℕ) => (compute n m a b).cost = limit m a

private theorem short_count (hm : 0 < m) (hu : residue m a ≠ 0)
    (hn : n ≤ m / m.gcd (residue m a)) :
    #(longest n m a) = n * m.gcd (residue m a) := by
  let u := residue m a
  let g := m.gcd u
  have eq (b : ℕ) (hb : b ∈ range m) :
      (if (compute n m a b).cost = limit m a then 1 else 0) =
        ∑ i ∈ range n, if m ≤ (u*i+b)%m+g then 1 else 0 := by
    have e : (compute n m a b).cost = limit m a ↔ Hit n m u b g := by
      rw [longest_iff n m _ _ hm hu,residue_nat,Nat.mod_eq_of_lt (mem_range.mp hb)]
    by_cases h : (compute n m a b).cost = limit m a
    · obtain ⟨i,lt,hit⟩ := e.mp h
      rw [ite_eq_left h, sum_eq_single_of_mem i (mem_range.mpr lt), ite_eq_left hit]
      intro j mem ne
      exact ite_eq_right (fun x => ne (hit_unique hm ((mem_range.mp mem).trans_le hn)
        (lt.trans_le hn) x hit))
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun i hi =>
        ite_eq_right fun x => h (e.mpr ⟨i,mem_range.mp hi,x⟩))).symm
  have s := sum_congr rfl eq
  rw [sum_boole,Nat.cast_id,sum_comm] at s
  have le : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)
  exact s.trans (by simp only [hits_at _ hm le,sum_const,card_range,smul_eq_mul,g,u])

/-- Count the intercepts in one residue period that exhaust the Euclidean trace. -/
theorem longest_count (n : ℕ) (hm : 0 < m) (hu : residue m a ≠ 0) :
    #(longest n m a) = min m (n * m.gcd (residue m a)) := by
  let g := m.gcd (residue m a)
  have hg : g ∣ m := Nat.gcd_dvd_left _ _
  by_cases hn : n ≤ m / g
  · exact (short_count hm hu hn).trans
      (min_eq_right (Nat.mul_le_of_le_div _ _ _ hn)).symm
  have eq := short_count hm hu (le_refl (m/g))
  rw [Nat.div_mul_cancel hg] at eq
  have sub : longest (m/g) m a ⊆ longest n m a := by
    intro b hb
    obtain ⟨lt, hit⟩ := mem_filter.mp hb
    obtain ⟨i,hi,ok⟩ := (longest_iff _ _ _ _ hm hu).mp hit
    exact mem_filter.mpr ⟨lt,(longest_iff _ _ _ _ hm hu).mpr ⟨i,by omega,ok⟩⟩
  have upper := card_le_card (show longest n m a ⊆ range m from filter_subset _ _)
  have lower := card_le_card sub
  have big := Nat.mul_le_mul_right g (show m/g ≤ n by omega)
  rw [Nat.div_mul_cancel hg] at big
  rw [card_range] at upper
  rw [min_eq_left big]
  omega
/-- The least length forcing the longest run for every signed intercept. -/
theorem every_iff (n : ℕ) (hm : 0 < m) (hu : residue m a ≠ 0) :
    (∀ b, (compute n m a b).cost = limit m a) ↔ m / m.gcd (residue m a) ≤ n := by
  have p := Nat.gcd_pos_of_pos_left (residue m a) hm
  have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left m (residue m a))
  constructor
  · intro all
    have h := longest_count n hm hu
    simp [longest,all] at h
    apply Nat.le_of_mul_le_mul_right _ p
    omega
  · intro hn b
    have big := Nat.mul_le_mul_right (m.gcd (residue m a)) hn
    rw [eq] at big
    have h := longest_count n hm hu
    rw [min_eq_left big] at h
    have same : longest n m a = range m :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [h,card_range])
    have mem : residue m b ∈ longest n m a := by
      rw [same]
      exact mem_range.mpr (residue_lt hm b)
    have ok := (longest_iff _ _ _ _ hm hu).mp (mem_filter.mp mem).2
    rw [residue_nat, Nat.mod_eq_of_lt (residue_lt hm b)] at ok
    exact (longest_iff _ _ _ _ hm hu).mpr ok

end AlgorithmAnalysis.FloorSum
