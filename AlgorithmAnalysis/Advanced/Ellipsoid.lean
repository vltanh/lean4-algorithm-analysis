module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
/-! Central cuts in exact real arithmetic. Dimension is d+1. The
oracle supplies coordinates adapted to the separating hyperplane.
All powers, determinants and inclusions refer to actual affine images. -/
namespace AlgorithmAnalysis.Ellipsoid
noncomputable section
open MeasureTheory Finset Real
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin (d+1) → ℝ
def unit (d : ℕ) : Set (Vec d) := {x | ∑ i, x i ^ 2 ≤ 1}

theorem finite (d : ℕ) : volume (unit d) ≠ ⊤ := by
  have h : unit d ⊆ Metric.closedBall (0 : Vec d) 1 := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have l : x i ^ 2 ≤ 1 :=
      (single_le_sum (f:=fun i => x i^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hx
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  exact ((measure_mono h).trans_lt measure_closedBall_lt_top).ne

theorem positive (d : ℕ) : 0 < (volume (unit d)).toReal := by
  let u : Set (Vec d) := {x | ∑ i, x i ^ 2 < 1}
  have o : IsOpen u := isOpen_lt (continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).pow 2)) continuous_const
  have z : u.Nonempty := ⟨0,by simp [u]⟩
  have b : u ⊆ unit d := by
    intro x h
    exact (show (∑ i, x i ^ 2) < 1 from h).le
  exact ENNReal.toReal_pos ((o.measure_pos volume z).trans_le (measure_mono b)).ne' (finite d)

structure Frame (d : ℕ) where
  center : Vec d
  A : Vec d →ₗ[ℝ] Vec d

def region (f : Frame d) : Set (Vec d) :=
  (fun x => -f.center + x) ⁻¹' (f.A '' unit d)
def ball (c : Vec d) (r : ℝ) : Frame d := ⟨c,r • LinearMap.id⟩
def mass (S : Set (Vec d)) := (volume S).toReal

theorem measure (f : Frame d) :
    volume (region f) = ENNReal.ofReal |LinearMap.det f.A| * volume (unit d) := by
  rw [region,measure_preimage_add,Measure.addHaar_image_linearMap]

theorem content (f : Frame d) :
    mass (region f) = |LinearMap.det f.A| * mass (unit d) := by
  rw [mass,measure,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),mass]

theorem compare {f g : Frame d} (incl : region f ⊆ region g) :
    mass (region f) ≤ mass (region g) := by
  apply ENNReal.toReal_mono _ (measure_mono incl)
  rw [measure]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite d)

theorem radius (c : Vec d) {r : ℝ} (p : 0 < r) :
    mass (region (ball c r)) = r^(d+1) * mass (unit d) := by
  rw [content,ball]
  simp [LinearMap.det_smul,Vec,abs_of_pos p]

def dim (d : ℕ) := (d:ℝ)+1
def short (d : ℕ) := dim d / (dim d+1)
def wide (d : ℕ) := √(1+1/(dim d^2-1))
def factor (d : ℕ) := short d * wide d ^ d

theorem one (d : ℕ) : 1 ≤ dim d := by unfold dim; simp
theorem den (d : ℕ) : 0 ≤ dim d^2-1 := by nlinarith [one d]
theorem short_pos (d : ℕ) : 0 < short d := by unfold short dim; positivity
theorem wide_sq (d : ℕ) : wide d^2 = 1+1/(dim d^2-1) :=
  Real.sq_sqrt (by have := den d; positivity)
theorem wide_pos (d : ℕ) : 0 < wide d := by unfold wide; have := den d; positivity
theorem factor_pos (d : ℕ) : 0 < factor d := mul_pos (short_pos d) (pow_pos (wide_pos d) d)

/-- The d=0 branch is bisection. There are no perpendicular axes. -/
theorem log_bound (d : ℕ) : log (factor d) ≤ -1/(2*(dim d+1)) := by
  have a := log_le_sub_one_of_pos (short_pos d)
  have b := log_le_sub_one_of_pos (sq_pos_of_pos (wide_pos d))
  rw [log_pow,wide_sq] at b
  rw [factor,log_mul (short_pos d).ne' (pow_pos (wide_pos d) d).ne',log_pow]
  have l : short d - 1 = -1/(dim d+1) := by
    have : 0 < dim d := by linarith [one d]
    unfold short; field_simp; ring
  rw [l] at a
  by_cases e : d=0
  · subst d; norm_num [dim] at *; linarith
  have w : 1 < dim d := by
    have : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
    unfold dim; linarith
  have v : (d:ℝ)*(1/(dim d^2-1)) = 1/(dim d+1) := by
    have : 0 < dim d^2-1 := by nlinarith
    have j : (d:ℝ) = dim d-1 := by simp [dim]
    rw [j]; field_simp; ring
  have u := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) d)
  norm_num at u v a
  rw [show -1/(2*(dim d+1)) = -(dim d+1)⁻¹/2 by field_simp]
  rw [neg_div,one_div] at a
  linarith


def shift (d : ℕ) : Vec d := Fin.cons (1/(dim d+1)) (fun _ => 0)
def axes (d : ℕ) : Vec d := Fin.cons (short d) (fun _ => wide d)
def shrink (d : ℕ) := (Matrix.diagonal (axes d)).mulVecLin
def update (f : Frame d) : Frame d :=
  ⟨f.center + f.A (shift d),f.A.comp (shrink d)⟩

theorem determinant (d : ℕ) : LinearMap.det (shrink d) = factor d := by
  rw [shrink,Matrix.det_mulVecLin,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp [axes,factor]

theorem contraction (f : Frame d) :
    mass (region (update f)) = mass (region f)*factor d := by
  rw [content,content]
  simp only [update,LinearMap.det_comp,determinant,abs_mul,abs_of_pos (factor_pos d)]
  ring

def half (f : Frame d) : Set (Vec d) :=
  {p | ∃ x ∈ unit d, 0 ≤ x 0 ∧ p = f.center + f.A x}

def rescale (x : Vec d) : Vec d := fun i => (x i-shift d i)/axes d i

theorem recover (x : Vec d) : shift d + shrink d (rescale x) = x := by
  funext i
  have p : 0 < axes d i := by
    cases i using Fin.cases with
    | zero => simpa [axes] using short_pos d
    | succ i => simpa [axes] using wide_pos d
  simp only [Pi.add_apply,shrink,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,rescale]
  field_simp
  ring

theorem tail (x : Vec d) :
    ∑ i : Fin d, rescale x i.succ ^ 2 =
      (∑ i : Fin d, x i.succ ^ 2) * ((dim d^2 - 1)/dim d^2) := by
  by_cases e : d=0
  · subst d; simp
  have v : 1 < dim d := by
    have : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
    unfold dim; linarith
  have : 0 < dim d^2-1 := by nlinarith
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [rescale,axes,shift,Fin.cons_succ,sub_zero,div_pow,wide_sq]
  have p : 0 < 1+1/(dim d^2-1) := by positivity
  rw [div_eq_iff p.ne']
  field_simp
  ring

theorem normalized {x : Vec d} (u : x ∈ unit d) (p : 0 ≤ x 0) : rescale x ∈ unit d := by
  change (∑ i, x i ^ 2) ≤ 1 at u
  change (∑ i, rescale x i ^ 2) ≤ 1
  rw [Fin.sum_univ_succ] at u ⊢
  rw [tail]
  have dp : 0 < dim d := by linarith [one d]
  have xn : x 0 ≤ 1 := by
    have q : 0 ≤ ∑ i : Fin d, x i.succ ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith
  have h : rescale x 0 = ((dim d+1)*x 0-1)/dim d := by
    simp only [rescale,axes,shift,Fin.cons_zero,short]
    field_simp
  rw [h,div_pow,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity : 0 < dim d^2)]
  have q := mul_le_mul_of_nonneg_right u (den d)
  have v := mul_nonneg (show 0 ≤ dim d+1 by linarith) (mul_nonneg p (sub_nonneg.mpr xn))
  linarith

theorem enclosure (f : Frame d) : half f ⊆ region (update f) := by
  rintro y ⟨x,u,p,rfl⟩
  refine ⟨rescale x,normalized u p,?_⟩
  change f.A (shrink d (rescale x)) = -(f.center + f.A (shift d)) + (f.center + f.A x)
  have h := congrArg f.A (recover x)
  rw [map_add] at h
  rw [← h]; abel


/-- A central separating cut is given in adapted coordinates on the
same ellipsoid. The oracle only needs to preserve feasible points
that are inside the current region. -/
inductive Decision (S : Set (Vec d)) (f : Frame d)
  | found : f.center ∈ S → Decision S f
  | cut (g : Frame d) : g.center = f.center → region g = region f →
      S ∩ region f ⊆ half g → Decision S f

abbrev Oracle (S : Set (Vec d)) := (f : Frame d) → Decision S f
variable {S : Set (Vec d)}

def run (o : Oracle S) : ℕ → Frame d → Option (Vec d)
  | 0,_ => none
  | k+1,f =>
    match o f with
    | .found _ => some f.center
    | .cut g _ _ _ => run o k (update g)

theorem trace (o : Oracle S) (k : ℕ) (f : Frame d) (start : S ⊆ region f) :
    match run o k f with
    | some x => x ∈ S
    | none => ∃ g : Frame d, S ⊆ region g ∧ mass (region g) = mass (region f)*factor d^k := by
  induction k generalizing f with
  | zero => exact ⟨f,start,by simp⟩
  | succ k ih =>
    rw [run]
    cases o f with
    | found h => exact h
    | cut g _ e incl =>
      have h : S ⊆ region (update g) :=
        fun x hx => enclosure g (incl ⟨hx,start hx⟩)
      have p := ih _ h
      dsimp only
      cases z : run o k (update g) with
      | some x => rw [z] at p; exact p
      | none =>
        rw [z] at p
        obtain ⟨r,u,v⟩ := p
        exact ⟨r,u,by rw [v,contraction,e,pow_succ]; ring⟩

def limit (d : ℕ) (R r : ℝ) := 2 * dim d * (dim d+1) * log (R/r)

theorem iterations {r R : ℝ} (a : 0 < r) (b : 0 < R) {k : ℕ}
    (h : r^(d+1) ≤ R^(d+1)*factor d^k) : (k:ℝ) ≤ limit d R r := by
  have e := Real.log_le_log (pow_pos a _) h
  rw [Real.log_mul (pow_pos b _).ne' (pow_pos (factor_pos d) _).ne',Real.log_pow,Real.log_pow,
      Real.log_pow,Nat.cast_succ] at e
  change dim d * log r ≤ dim d * log R + (k:ℝ)*log (factor d) at e
  have w := mul_le_mul_of_nonneg_left (log_bound d) (Nat.cast_nonneg (α:=ℝ) k)
  have v : 0 < 2*(dim d+1) := by linarith [one d]
  have z := mul_le_mul_of_nonneg_right (e.trans (add_le_add_right w _)) v.le
  rw [add_mul,mul_assoc (k:ℝ),div_mul_cancel₀ _ v.ne'] at z
  rw [limit,Real.log_div b.ne' a.ne']
  linarith

theorem failure (o : Oracle S) {k : ℕ} {c z : Vec d} {R r : ℝ}
    (a : 0 < r) (b : 0 < R) (inner : region (ball z r) ⊆ S)
    (outer : S ⊆ region (ball c R)) (miss : run o k (ball c R) = none) :
    (k:ℝ) ≤ limit d R r := by
  have p := trace o k _ outer
  rw [miss] at p
  obtain ⟨g,h,w⟩ := p
  have e := compare (inner.trans h)
  rw [radius _ a,w,radius _ b,mul_right_comm (R^(d+1))] at e
  exact iterations a b (le_of_mul_le_mul_right e (positive d))

def budget (d : ℕ) (R r : ℝ) := ⌊limit d R r⌋₊ + 1

theorem feasible (o : Oracle S) {c z : Vec d} {R r : ℝ}
    (a : 0 < r) (b : 0 < R) (inner : region (ball z r) ⊆ S)
    (outer : S ⊆ region (ball c R)) :
    ∃ x ∈ S, run o (budget d R r) (ball c R) = some x := by
  have p := trace o (budget d R r) _ outer
  cases e : run o (budget d R r) (ball c R) with
  | some x => rw [e] at p; exact ⟨x,p,rfl⟩
  | none =>
    have k := failure o a b inner outer e
    simp only [budget,Nat.cast_add,Nat.cast_one] at k
    exact False.elim ((not_lt.mpr k) (Nat.lt_floor_add_one _))

end
end AlgorithmAnalysis.Ellipsoid
