module
public import AlgorithmAnalysis.Advanced.Incremental
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Minimum enclosing disk via forced boundary points. One arbitrary
input is a permanent containment constraint. The primitive subproblem
has this anchor and at most three prescribed boundary incidences. -/
namespace AlgorithmAnalysis.Disk
noncomputable section
open Incremental
abbrev Point := Fin 2 → ℝ
abbrev Lift := Fin 3 → ℝ

def center (x : Lift) : Point := ![x 0,x 1]
def pack (z : Point) (r : ℝ) : Lift := ![z 0,z 1,r-z 0^2-z 1^2]
def dist2 (z p : Point) := (z 0-p 0)^2 + (z 1-p 1)^2
def radius2 (x : Lift) := x 0^2+x 1^2+x 2

def plane (p : Point) : Lift →ₗ[ℝ] ℝ where
  toFun x := 2*p 0*x 0+2*p 1*x 1+x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' a x := by simp; ring

def bound (p : Point) := p 0^2+p 1^2
def box (p : Point) := {x | bound p ≤ plane p x}

theorem pack_eq (z : Point) (r : ℝ) : center (pack z r) = z ∧ radius2 (pack z r) = r := by
  constructor
  · funext i; fin_cases i <;> rfl
  · simp [radius2,pack]

theorem contains (p : Point) (x : Lift) :
    bound p ≤ plane p x ↔ dist2 (center x) p ≤ radius2 x := by
  simp [plane,dist2,radius2,center,bound]
  constructor <;> intro h <;> linarith

theorem convex (p : Point) : Convex ℝ (box p) := by
  intro x hx y hy a b ap bp u
  change bound p ≤ plane p _ at hx hy ⊢
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx ap,mul_le_mul_of_nonneg_left hy bp,
    congrArg (fun z => z*bound p) u]

theorem identity (x y : Lift) (a b : ℝ) (u : a+b=1) :
    radius2 (a • x + b • y) = a*radius2 x+b*radius2 y-a*b*dist2 (center x) (center y) := by
  have e : b=1-a := by linarith
  rw [e]
  simp [radius2,dist2,center]; ring

theorem strict (p : Point) (x : Lift) (_ : x ∈ box p) (y : Lift) (_ : y ∈ box p)
    (ne : x ≠ y) (le : radius2 x ≤ radius2 y)
    (a b : ℝ) (ap : 0<a) (bp : 0<b) (u : a+b=1) : radius2 (a • x + b • y) < radius2 y := by
  rw [identity _ _ _ _ u]
  have l : 0 ≤ dist2 (center x) (center y) := by unfold dist2; positivity
  have k : radius2 x < radius2 y ∨ 0 < dist2 (center x) (center y) := by
    by_contra! e
    have w := e.2
    simp [dist2,center] at w
    have u0 : x 0=y 0 := by nlinarith [sq_nonneg (x 1-y 1)]
    have u1 : x 1=y 1 := by nlinarith [sq_nonneg (x 0-y 0)]
    have r := le_antisymm le e.1
    simp only [radius2,u0,u1] at r
    have u2 : x 2=y 2 := by linarith
    apply ne
    funext i; fin_cases i
    · exact u0
    · exact u1
    · exact u2
  have z := congrArg (fun r => r*radius2 y) u
  rcases k with k|k
  · linarith [mul_nonneg (mul_pos ap bp).le l,mul_lt_mul_of_pos_left k ap]
  linarith [mul_pos (mul_pos ap bp) k,mul_le_mul_of_nonneg_left le ap.le]

variable {I : Type} [DecidableEq I]
def disks (p : Point) (q : I → Point) : Problem I Lift ℝ :=
  ⟨box p,convex p,fun i => plane (q i),fun i => bound (q i),radius2,
    contour (convex p) radius2 (strict p),strict p⟩

theorem bounded (p : Point) (x : Lift) (r : ℝ)
    (h : x ∈ box p) (e : radius2 x ≤ r) : ‖x‖ ≤ 2*r + 2*bound p + 1 := by
  have l := (contains p x).mp h
  simp [center,dist2,radius2] at l
  unfold radius2 at e
  have b : 0 ≤ r := by nlinarith [sq_nonneg (x 0-p 0),sq_nonneg (x 1-p 1)]
  have c : 0 ≤ bound p := by unfold bound; positivity
  have k : x 0^2+x 1^2 ≤ 2*r+2*bound p := by
    unfold bound
    linarith [sq_nonneg (x 0-2*p 0),sq_nonneg (x 1-2*p 1)]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  fin_cases i
  · change _ ≤ x 0 ∧ x 0 ≤ _
    constructor <;> nlinarith [sq_nonneg (x 1),sq_nonneg (x 0-1),sq_nonneg (x 0+1)]
  · change _ ≤ x 1 ∧ x 1 ≤ _
    constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1-1),sq_nonneg (x 1+1)]
  · change _ ≤ x 2 ∧ x 2 ≤ _
    constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]


theorem continuous : Continuous radius2 := by unfold radius2; fun_prop

omit [DecidableEq I] in
theorem base_min (p : Point) (q : I → Point) (T : Finset I)
    (g : Possible (disks p q) T ∅) : ∃ x, Opt (disks p q) T ∅ x := by
  obtain ⟨y,f⟩ := g
  let A := {x | Feasible (disks p q) T ∅ x}
  let C := A ∩ {x | radius2 x ≤ radius2 y}
  have eq : A = box p ∩ ⋂ i ∈ T, {x | plane (q i) x = bound (q i)} := by
    ext x
    simp [A,Feasible,disks]
  have ca : IsClosed A := by
    rw [eq]
    apply IsClosed.inter
    · exact isClosed_le continuous_const (plane p).continuous_of_finiteDimensional
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (plane _).continuous_of_finiteDimensional continuous_const
  have cc : IsCompact C := by
    apply (isCompact_closedBall (0:Lift) (2*radius2 y + 2*bound p+1)).of_isClosed_subset
      (ca.inter (isClosed_le continuous continuous_const))
    intro x h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bounded p x _ h.1.1 h.2
  obtain ⟨x,⟨m,v⟩,u⟩ := cc.exists_isMinOn ⟨y,f,le_refl (radius2 y)⟩ continuous.continuousOn
  have low (z) (h : Feasible (disks p q) T ∅ z) : radius2 x ≤ radius2 z := by
    rcases le_total (radius2 z) (radius2 y) with l|l
    · exact u ⟨h,l⟩
    exact le_trans v l
  refine ⟨x,m,fun z h ne => ?_⟩
  have a : Feasible (disks p q) T ∅ x := m
  have l := low z h
  apply lt_of_le_of_ne l
  intro eq
  have r := strict p x a.1 z h.1 ne l (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [← eq] at r
  apply (not_le.mpr r)
  apply low
  refine ⟨convex p a.1 h.1 (by norm_num) (by norm_num) (by norm_num),?_,by simp⟩
  intro i hi
  rw [map_add,map_smul,map_smul,a.2.1 _ hi,h.2.1 _ hi,smul_eq_mul]
  ring

def primitive (p : Point) (q : I → Point) := oracle (disks p q) (fun T _ => base_min p q T)

def answer (p : Point) (q : I → Point) (pick : Choice I) (S : Finset I) :=
  solve (disks p q) (primitive p q) pick ∅ S

def Covers (p : Point) (q : I → Point) (S : Finset I) (z : Point) (r : ℝ) :=
  dist2 z p ≤ r ∧ ∀ i ∈ S, dist2 z (q i) ≤ r

omit [DecidableEq I] in
theorem lift_iff (p : Point) (q : I → Point) (S : Finset I) (x : Lift) :
    Feasible (disks p q) ∅ S x ↔ Covers p q S (center x) (radius2 x) := by
  simp [Feasible,disks,Holds,box,Covers,contains]

omit [DecidableEq I] in
theorem exists_disk (p : Point) (q : I → Point) (S : Finset I) :
    Possible (disks p q) ∅ S := by
  let r := ∑ i ∈ S, dist2 p (q i)
  refine ⟨pack p r,(lift_iff _ _ _ _).mpr ?_⟩
  rw [(pack_eq _ _).1,(pack_eq _ _).2]
  have nn (i) (_ : i ∈ S) : 0 ≤ dist2 p (q i) := by unfold dist2; positivity
  exact ⟨by simpa [dist2] using (show 0 ≤ r from Finset.sum_nonneg nn),
    fun _ h => Finset.single_le_sum nn h⟩

omit [DecidableEq I] in
theorem small (p : Point) (q : I → Point) (T : Finset I) (h : Fits (disks p q) T) :
    T.card ≤ 3 := by
  unfold Fits at h
  simp [Lift] at h
  omega

theorem enclosing (p : Point) (q : I → Point) (pick : Choice I) (S : Finset I) :
    let x := answer p q pick S
    Covers p q S (center x) (radius2 x) ∧
    (∀ z r, Covers p q S z r → radius2 x ≤ r) ∧
    tests (primitive p q) pick ∅ S ≤ 16*S.card := by
  obtain ⟨h,b⟩ := seidel (primitive p q) pick S (exists_disk _ _ _)
  refine ⟨(lift_iff _ _ _ _).mp h.1,fun z r c => ?_,?_⟩
  · have f : Feasible (disks p q) ∅ S (pack z r) := by
      rw [lift_iff,(pack_eq _ _).1,(pack_eq _ _).2]
      exact c
    by_cases e : answer p q pick S = pack z r
    · exact (congrArg radius2 e).trans (pack_eq _ _).2 |>.le
    exact le_trans (le_of_lt (h.2 _ f e)) (pack_eq z r).2.le
  · norm_num [Lift,coefficient] at b
    linarith

end
end AlgorithmAnalysis.Disk
