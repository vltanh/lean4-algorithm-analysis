module
public import AlgorithmAnalysis.Advanced.Taxicab
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice points on a segment

Clear the denominator of an affine parameter. A Bézout combination
recovers the index of any lattice point in the primitive step sequence.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lattice
open Taxicab
variable {a b c p : Point}

/-- Integer points with a rational affine parameter in the closed unit interval. -/
def segment (a b : Point) : Set Point :=
  {p | ∃ m r : ℤ, 0 < m ∧ 0 ≤ r ∧ r ≤ m ∧
    m*(p.1-a.1) = r*(b.1-a.1) ∧ m*(p.2-a.2) = r*(b.2-a.2)}

@[simp] theorem start_mem (a b : Point) : a ∈ segment a b :=
  ⟨1,0,by decide,by decide,by decide,by simp,by simp⟩

@[simp] theorem end_mem (a b : Point) : b ∈ segment a b :=
  ⟨1,1,by decide,by decide,by decide,rfl,rfl⟩

theorem reverse_mem (h : p ∈ segment a b) : p ∈ segment b a := by
  obtain ⟨m,r,hm,lo,hi,x,y⟩ := h
  exact ⟨m,m-r,hm,by omega,by omega,by linarith,by linarith⟩

theorem reverse (a b : Point) : segment a b = segment b a :=
  Set.ext fun _ => ⟨reverse_mem,reverse_mem⟩

theorem between {x y z m r : ℤ} (hm : 0 < m) (lo : 0 ≤ r) (hi : r ≤ m)
    (eq : m*(z-x) = r*(y-x)) : min x y ≤ z ∧ z ≤ max x y := by
  rcases le_total x y with xy | yx
  · rw [min_eq_left xy, max_eq_right xy]
    have a := mul_nonneg lo (sub_nonneg.mpr xy)
    have b := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr xy)
    constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith
  · rw [min_eq_right yx, max_eq_left yx]
    have a := mul_nonneg lo (sub_nonneg.mpr yx)
    have b := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr yx)
    constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith

def OnEdge (a b p : Point) : Prop :=
  triangle a b p = 0 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

instance (a b p : Point) : Decidable (OnEdge a b p) := by unfold OnEdge; infer_instance

theorem collinear (h : p ∈ segment a b) : triangle a b p = 0 := by
  obtain ⟨m,r,hm,_,_,x,y⟩ := h
  apply mul_left_cancel₀ hm.ne'
  rw [triangle, mul_sub, mul_left_comm, y, mul_left_comm m, x]
  ring

theorem on_edge : p ∈ segment a b ↔ OnEdge a b p := by
  constructor
  · intro h
    have det := collinear h
    obtain ⟨m,r,hm,lo,hi,x,y⟩ := h
    obtain ⟨xl,xh⟩ := between hm lo hi x
    exact ⟨det,xl,xh,between hm lo hi y⟩
  · rintro ⟨det,xl,xh,yl,yh⟩
    rw [triangle] at det
    rcases lt_trichotomy a.1 b.1 with lt | eq | gt
    · exact ⟨b.1-a.1,p.1-a.1,by omega,by omega,by omega,mul_comm _ _,by linarith⟩
    · rcases lt_trichotomy a.2 b.2 with lt | eq' | gt
      · exact ⟨b.2-a.2,p.2-a.2,by omega,by omega,by omega,by linarith,mul_comm _ _⟩
      · have : p = a := Prod.ext (by omega) (by omega)
        rw [this]; exact start_mem _ _
      · exact ⟨a.2-b.2,a.2-p.2,by omega,by omega,by omega,by linarith,by ring⟩
    · exact ⟨a.1-b.1,a.1-p.1,by omega,by omega,by omega,by ring,by linarith⟩

def steps (a b : Point) := Int.gcd (b.1-a.1) (b.2-a.2)

theorem steps_symm (a b : Point) : steps a b = steps b a := by
  simp only [steps, Int.gcd_def, ← Int.natAbs_neg (a.1-b.1), ← Int.natAbs_neg (a.2-b.2),
    neg_sub]

theorem no_steps : steps a b = 0 ↔ a = b := by
  simp [steps, Int.gcd_eq_zero_iff, Prod.ext_iff, sub_eq_zero, eq_comm]

theorem steps_pos (h : a ≠ b) : 0 < (steps a b : ℤ) := by
  have : steps a b ≠ 0 := mt no_steps.mp h
  omega

theorem steps_dvd (a b c : Point) : (steps a b : ℤ) ∣ triangle a b c :=
  Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _))
    (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _))

theorem split_steps (h : p ∈ segment a b) : steps a p + steps p b = steps a b := by
  obtain ⟨m,r,hm,lo,hi,x,y⟩ := h
  have u : m*(b.1-p.1) = (m-r)*(b.1-a.1) := by linarith
  have v : m*(b.2-p.2) = (m-r)*(b.2-a.2) := by linarith
  have sum : r.natAbs+(m-r).natAbs = m.natAbs := by omega
  unfold steps
  apply Nat.mul_left_cancel (show 0 < m.natAbs by omega)
  rw [Nat.mul_add, ← Int.gcd_mul_left, ← Int.gcd_mul_left, x, y, u, v,
    Int.gcd_mul_left, Int.gcd_mul_left, ← Nat.add_mul, sum]

def point (a b : Point) (i : ℕ) : Point :=
  (a.1 + i*((b.1-a.1) / (steps a b : ℤ)), a.2 + i*((b.2-a.2) / (steps a b : ℤ)))

theorem param (a b : Point) (i : ℕ) :
    (steps a b : ℤ)*((point a b i).1-a.1) = i*(b.1-a.1) ∧
    (steps a b : ℤ)*((point a b i).2-a.2) = i*(b.2-a.2) := by
  simp only [point, add_sub_cancel_left, steps]
  constructor
  · rw [mul_left_comm, Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
  · rw [mul_left_comm, Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]

theorem point_mem (ne : a ≠ b) {i : ℕ} (hi : i ≤ steps a b) : point a b i ∈ segment a b :=
  ⟨steps a b,i,steps_pos ne,by omega,by omega,param _ _ _⟩

theorem point_injective (ne : a ≠ b) : Function.Injective (point a b) := by
  intro i j eq
  obtain ⟨u,v⟩ := param a b i
  rw [eq, (param _ _ _).1] at u
  rw [eq, (param _ _ _).2] at v
  by_cases x : b.1-a.1 = 0
  · have y : b.2-a.2 ≠ 0 := fun e => ne (Prod.ext (by omega) (by omega))
    exact Int.natCast_inj.mp (mul_right_cancel₀ y v.symm)
  · exact Int.natCast_inj.mp (mul_right_cancel₀ x u.symm)

@[simp] theorem first_point (a b : Point) : point a b 0 = a := by simp [point]

theorem last_point (a b : Point) : point a b (steps a b) = b := by
  unfold point steps
  rw [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _), Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]
  simp

theorem locate (ne : a ≠ b) (h : p ∈ segment a b) :
    ∃ i ≤ steps a b, point a b i = p := by
  obtain ⟨m,r,hm,lo,hi,x,y⟩ := h
  let A := Int.gcdA (b.1-a.1) (b.2-a.2)
  let B := Int.gcdB (b.1-a.1) (b.2-a.2)
  let q := (p.1-a.1)*A+(p.2-a.2)*B
  have bez : (steps a b : ℤ) = (b.1-a.1)*A+(b.2-a.2)*B := Int.gcd_eq_gcd_ab _ _
  have scale : m*q = r*(steps a b : ℤ) := by
    unfold q
    rw [mul_add, ← mul_assoc, ← mul_assoc m, x, y, bez]
    ring
  have gp := steps_pos ne
  have positive : 0 ≤ q := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_zero, scale]
    exact mul_nonneg lo gp.le
  have bound : q ≤ (steps a b : ℤ) := by
    apply le_of_mul_le_mul_left _ hm
    rw [scale]
    exact mul_le_mul_of_nonneg_right hi gp.le
  have recover (s t u z : ℤ) (e : (steps a b : ℤ)*(s-u) = q*t)
      (f : m*(z-u) = r*t) : s = z := by
    have eq : s-u = z-u := by
      apply mul_left_cancel₀ gp.ne'
      apply mul_left_cancel₀ hm.ne'
      rw [e, ← mul_assoc, scale, mul_left_comm m, f]
      ring
    omega
  refine ⟨q.toNat, by omega, ?_⟩
  obtain ⟨u,v⟩ := param a b q.toNat
  rw [Int.toNat_of_nonneg positive] at u v
  exact Prod.ext (recover _ _ _ _ u x) (recover _ _ _ _ v y)

theorem segment_count (a b : Point) : (segment a b).ncard = steps a b + 1 := by
  by_cases ne : a = b
  · have eq : segment a b = {a} := by
      subst b
      ext p
      simp [on_edge, OnEdge, triangle, Prod.ext_iff]
      omega
    rw [eq, no_steps.mpr ne, Set.ncard_singleton]
  let f : Fin (steps a b + 1) → Point := fun i => point a b i.val
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (point_injective ne eq)
  have eq : segment a b = Set.range f := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := locate ne h
      exact ⟨⟨i,by omega⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact point_mem ne (Nat.le_of_lt_succ i.isLt)
  rw [eq, Set.ncard_range_of_injective inj, Nat.card_fin]

theorem segment_finite (a b : Point) : (segment a b).Finite :=
  Set.finite_of_ncard_pos (by rw [segment_count]; omega)

def halfOpen (a b : Point) := segment a b \ {b}

theorem halfOpen_count (a b : Point) : (halfOpen a b).ncard = steps a b := by
  rw [halfOpen, Set.ncard_sdiff_singleton_of_mem (end_mem a b), segment_count, Nat.add_sub_cancel]

end AlgorithmAnalysis.Lattice
