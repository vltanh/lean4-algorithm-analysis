module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Random hyperplane rounding. The only sampling hypothesis is a
uniform unoriented direction in each edge plane. Joint independence
across edges is neither required nor expected. -/
namespace AlgorithmAnalysis.Hyperplane
noncomputable section
open Real MeasureTheory

set_option maxHeartbeats 1000000 in
theorem numeric :
    0.7246113537807 ≤ sin 0.810470283181176 ∧ sin 0.810470283181176 ≤ 0.7246113537808 ∧ cos 0.810470283181176 ≤ 0.6891577366410 := by
  have p : (0:ℝ) < 0.810470283181176 := by norm_num
  refine ⟨le_trans ?_ (sum_lt_sin_of_pos p (n:=8) (by decide) (by decide)).le,
    (sin_lt_sum_of_pos p (n:=9) (by decide)).le.trans ?_,
    (cos_le_sum _ (n:=9) (by decide)).trans ?_⟩
  all_goals norm_num [Finset.sum_range_succ,Nat.factorial]

theorem tangent {y : ℝ} (h : 0 ≤ y) (k : y ≤ π/2) :
    cos y ≤ cos 0.810470283181176 - sin 0.810470283181176 * (y-0.810470283181176) := by
  have u : (0.810470283181176:ℝ) ∈ Set.Icc (-(π/2)) (π/2) :=
    ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  have v : y ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith,k⟩
  have b : ConcaveOn ℝ (Set.Icc (-(π/2)) (π/2)) cos := strictConcaveOn_cos_Icc.concaveOn
  rcases lt_trichotomy y 0.810470283181176 with l|l|l
  · have t := ConcaveOn.le_slope_of_hasDerivAt b v u l (hasDerivAt_cos _)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr l)] at t
    linarith
  · simp [l]
  · have t := ConcaveOn.slope_le_of_hasDerivAt b u v l (hasDerivAt_cos _)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr l)] at t
    linarith

theorem ratio {x : ℝ} (h : 0 ≤ x) (k : x ≤ π) :
    0.87856720578 * ((1-cos x)/2) ≤ x/π := by
  rcases le_total x (π/2) with e|e
  · have p := mul_le_sin (x:=π/2-x) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at p
    have pp := pi_pos
    have g : 1-cos x ≤ 2*x/π := by
      field_simp at p ⊢
      linarith
    linarith [cos_le_one x,show 2*x/π=2*(x/π) by ring]
  have t := tangent (y:=π-x) (by linarith) (by linarith)
  rw [cos_pi_sub] at t
  obtain ⟨l,r,b⟩ := numeric
  have u : 1-cos x ≤ 0.7246113537807*x := by
    have w := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
    linarith [pi_gt_d20]
  rw [le_div_iff₀ pi_pos]
  have z := mul_le_mul_of_nonneg_right pi_lt_d20.le (show 0 ≤ 1-cos x from sub_nonneg.mpr (cos_le_one _))
  linarith

/- A matching numerical ceiling on this edgewise comparison. -/
set_option maxHeartbeats 1000000 in
theorem ceiling :
    ∃ x ∈ Set.Icc (0:ℝ) π, x/π < 0.87856720579 * ((1-cos x)/2) := by
  have c : (0.6891577366409:ℝ) ≤ cos 0.810470283181176 := by
    apply le_trans _ (sum_lt_cos (by norm_num) (n:=8) (by decide) (by decide)).le
    norm_num [Finset.sum_range_succ,Nat.factorial]
  refine ⟨π-0.810470283181176,⟨by linarith [pi_gt_three],by linarith⟩,?_⟩
  rw [cos_pi_sub,div_lt_iff₀ pi_pos]
  have h := mul_le_mul_of_nonneg_right c pi_pos.le
  linarith [pi_lt_d20,pi_gt_d20]

theorem split {θ u : ℝ} (a : 0 ≤ θ) (b : θ ≤ π) (p : 0 < u) (q : u < π) :
    sin u * sin (u-θ) < 0 ↔ u < θ := by
  have pos := sin_pos_of_pos_of_lt_pi p q
  rw [← mul_zero (sin u), mul_lt_mul_iff_right₀ pos]
  rcases lt_trichotomy u θ with e|e|e
  · have h := sin_pos_of_pos_of_lt_pi (x:=θ-u) (by linarith) (by linarith)
    rw [← neg_sub, sin_neg] at h
    exact iff_of_true (by linarith) e
  · simp [e]
  · have h := sin_pos_of_pos_of_lt_pi (x:=u-θ) (by linarith) (by linarith)
    exact iff_of_false (by linarith) (by linarith)


variable {Ω V E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def sign (x : ℝ) := decide (0 < x)
def earn (w x y : ℝ) := if sign x = sign y then 0 else w

theorem signs {x y : ℝ} (a : x ≠ 0) (b : y ≠ 0) :
    sign x ≠ sign y ↔ x*y < 0 := by
  rw [mul_neg_iff]
  rcases lt_or_gt_of_ne a with u|u <;> rcases lt_or_gt_of_ne b with v|v <;>
    simp [sign,u,v,not_lt.mpr u.le,not_lt.mpr v.le]

/-- The sampler exposes its projected polar coordinates in the plane
of the two unit vectors. The oriented representative may be flipped,
so the common scale can have either sign. -/
def UniformPlane (μ : Measure Ω) (θ : ℝ) (x y : Ω → ℝ) :=
  ∃ u : Ω → ℝ, Measurable u ∧
    (∀ t ∈ Set.Icc (0:ℝ) π, μ.real {w | u w < t} = t/π) ∧
    ∀ᵐ w ∂μ, 0 < u w ∧ u w < π ∧ x w ≠ 0 ∧ y w ≠ 0 ∧
      ∃ r : ℝ, r ≠ 0 ∧ x w = r*sin (u w) ∧ y w = r*sin (u w-θ)

theorem angle {x y : Ω → ℝ} {θ : ℝ} (a : 0 ≤ θ) (b : θ ≤ π)
    (p : UniformPlane μ θ x y) (w : ℝ) :
    Integrable (fun o => earn w (x o) (y o)) μ ∧
      (∫ o, earn w (x o) (y o) ∂μ) = w*(θ/π) := by
  obtain ⟨u,m,c,h⟩ := p
  have ms : MeasurableSet {o | u o < θ} := measurableSet_lt m measurable_const
  have eq : (fun o => earn w (x o) (y o)) =ᵐ[μ]
      Set.indicator {o | u o < θ} (fun _ => w) := by
    filter_upwards [h] with o ho
    obtain ⟨l,k,nx,ny,r,ne,hx,hy⟩ := ho
    have same : sign (x o) ≠ sign (y o) ↔ u o < θ := by
      rw [signs nx ny,hx,hy,show r*sin (u o)*(r*sin (u o-θ)) =
        r^2*(sin (u o)*sin (u o-θ)) by ring,← mul_zero (r^2),
        mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero ne),split a b l k]
    simp only [earn,Set.indicator,Set.mem_ofPred_eq]
    split_ifs <;> tauto
  refine ⟨((integrable_const w).indicator ms).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_indicator_const _ ms,c θ ⟨a,b⟩,smul_eq_mul,mul_comm]

def relaxation (edges : Finset E) (w θ : E → ℝ) :=
  ∑ e ∈ edges, w e * ((1-cos (θ e))/2)

def weight (edges : Finset E) (w : E → ℝ) (s t : E → V) (z : V → ℝ) :=
  ∑ e ∈ edges, earn (w e) (z (s e)) (z (t e))

/-- A single random vector is shared by every endpoint of every edge.
An additive relaxation error is allowed. -/
theorem rounding (edges : Finset E) (w θ : E → ℝ) (s t : E → V) (z : Ω → V → ℝ)
    (nn : ∀ e ∈ edges, 0 ≤ w e) (bounds : ∀ e ∈ edges, θ e ∈ Set.Icc (0:ℝ) π)
    (law : ∀ e ∈ edges, UniformPlane μ (θ e) (fun o => z o (s e)) (fun o => z o (t e)))
    {opt err : ℝ} (solver : opt-err ≤ relaxation edges w θ) :
    (∫ o, weight edges w s t (z o) ∂μ) = ∑ e ∈ edges, w e*(θ e/π) ∧
    0.87856720578*(opt-err) ≤ ∫ o, weight edges w s t (z o) ∂μ := by
  have a (e) (h : e ∈ edges) := angle (bounds e h).1 (bounds e h).2 (law e h) (w e)
  have eq : (∫ o, weight edges w s t (z o) ∂μ) = ∑ e ∈ edges, w e*(θ e/π) := by
    unfold weight
    rw [integral_finsetSum edges (fun e h => (a e h).1)]
    exact Finset.sum_congr rfl fun e h => (a e h).2
  rw [eq]
  refine ⟨rfl,(mul_le_mul_of_nonneg_left solver (by norm_num : (0:ℝ) ≤ 0.87856720578)).trans ?_⟩
  rw [relaxation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ratio (bounds e h).1 (bounds e h).2) (nn e h)


def objective (edges : Finset E) (w : E → ℝ) (s t : E → V)
    {d : ℕ} (v : V → Fin d → ℝ) :=
  ∑ e ∈ edges, w e * ((1-∑ i, v (s e) i * v (t e) i)/2)

def label (p : V → Bool) (v : V) : ℝ := if p v then 1 else -1

theorem embedding (edges : Finset E) (w : E → ℝ) (s t : E → V) (p : V → Bool) :
    let v : V → Fin 1 → ℝ := fun i _ => label p i
    (∀ i, ∑ j, v i j ^ 2 = 1) ∧ objective edges w s t v = weight edges w s t (label p) := by
  dsimp only
  constructor
  · intro i
    cases h : p i <;> norm_num [label,h]
  · apply Finset.sum_congr rfl
    intro e _
    cases a : p (s e) <;> cases b : p (t e) <;> norm_num [label,earn,sign,a,b]

def project {d : ℕ} (v : V → Fin d → ℝ) (g : Ω → Fin d → ℝ) (o : Ω) (i : V) :=
  ∑ j, v i j * g o j

theorem guarantee (edges : Finset E) (w θ : E → ℝ) (s t : E → V) {d : ℕ}
    (v : V → Fin d → ℝ) (g : Ω → Fin d → ℝ) (err : ℝ)
    (nn : ∀ e ∈ edges, 0 ≤ w e) (bounds : ∀ e ∈ edges, θ e ∈ Set.Icc (0:ℝ) π)
    (dot : ∀ e ∈ edges, cos (θ e) = ∑ i, v (s e) i * v (t e) i)
    (law : ∀ e ∈ edges, UniformPlane μ (θ e)
      (fun o => project v g o (s e)) (fun o => project v g o (t e)))
    (solver : ∀ (m : ℕ) (u : V → Fin m → ℝ), (∀ i, ∑ j, u i j^2 = 1) →
      objective edges w s t u - err ≤ objective edges w s t v) (p : V → Bool) :
    0.87856720578*(weight edges w s t (label p)-err) ≤
      ∫ o, weight edges w s t (project v g o) ∂μ := by
  obtain ⟨u,e⟩ := embedding edges w s t p
  have b := solver 1 _ u
  rw [e] at b
  have r : objective edges w s t v = relaxation edges w θ := by
    apply Finset.sum_congr rfl
    intro i h
    rw [dot i h]
  exact (rounding edges w θ s t (project v g) nn bounds law (b.trans_eq r)).2

end
end AlgorithmAnalysis.Hyperplane
