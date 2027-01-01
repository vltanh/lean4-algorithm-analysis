module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exponential weights on full-information losses in [0,1]. The
regret inequality retains the observed second moments, before
specializing to a horizon-dependent constant learning rate. -/

@[expose] public section
namespace AlgorithmAnalysis.Weights
open Finset Real
noncomputable section

theorem envelope (x : ℝ) (h : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have p : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  have a := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg h) p
  nlinarith [sq_nonneg (x^2)]

variable {I : Type} [Fintype I]

def mass (w : I → ℝ) := ∑ i, w i
def avg (w l : I → ℝ) := (∑ i, w i*l i) / mass w
def update (η : ℝ) (w l : I → ℝ) (i : I) := w i * exp (-(η*l i))
def gap (w : I → ℝ) (i : I) := log (mass w) - log (w i)

theorem positive {w : I → ℝ} (p : ∀ i, 0 < w i) (i : I) :
    0 < mass w ∧ 0 ≤ gap w i := by
  have h : w i ≤ mass w := single_le_sum (fun j _ => (p j).le) (mem_univ i)
  exact ⟨(p i).trans_le h,sub_nonneg.mpr (log_le_log (p i) h)⟩

theorem step {η : ℝ} (e : 0 ≤ η) {w l : I → ℝ} (p : ∀ i, 0 < w i)
    (ok : ∀ i, 0 ≤ l i) (i : I) :
    η*(avg w l-l i) + gap (update η w l) i ≤
      gap w i + η^2/2 * avg w (fun j => l j^2) := by
  have next (j : I) : 0 < update η w l j := mul_pos (p j) (exp_pos _)
  have a := (positive p i).1
  have b := (positive next i).1
  have point (j : I) :
      update η w l j ≤ w j - η*(w j*l j) + η^2/2*(w j*l j^2) := by
    unfold update
    refine (mul_le_mul_of_nonneg_left (envelope _ (mul_nonneg e (ok j))) (p j).le).trans ?_
    exact le_of_eq (by ring)
  have z := sum_le_sum (s := univ) fun j _ => point j
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at z
  have le : mass (update η w l) / mass w ≤
      1 - η*avg w l + η^2/2 * avg w (fun j => l j^2) := by
    rw [div_le_iff₀ a]
    refine z.trans ?_
    unfold avg mass
    unfold mass at a
    field_simp
    exact le_of_eq (by ring)
  have logs := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne'] at logs
  have upd : log (update η w l i) = log (w i) - η*l i := by
    rw [update,log_mul (p i).ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]
  unfold gap
  rw [upd]
  linarith

def loss (η : ℝ) (w : I → ℝ) : List (I → ℝ) → ℝ
  | [] => 0
  | l::ls => avg w l + loss η (update η w l) ls

def moment (η : ℝ) (w : I → ℝ) : List (I → ℝ) → ℝ
  | [] => 0
  | l::ls => avg w (fun j => l j^2) + moment η (update η w l) ls

def expert (i : I) (ls : List (I → ℝ)) := (ls.map fun l => l i).sum

theorem regret {η : ℝ} (e : 0 ≤ η) (w : I → ℝ) (p : ∀ i, 0 < w i)
    (ls : List (I → ℝ)) (ok : ∀ l ∈ ls, ∀ i, 0 ≤ l i) (i : I) :
    η*(loss η w ls - expert i ls) ≤ gap w i + η^2/2 * moment η w ls := by
  induction ls generalizing w with
  | nil => simpa [loss,moment,expert] using (positive p i).2
  | cons l ls ih =>
    have a := step e p (ok l (by simp)) i
    have h := ih (update η w l) (fun j => mul_pos (p j) (exp_pos _))
      (fun x hx => ok x (by simp [hx]))
    simp only [loss,expert,List.map_cons,List.sum_cons,moment] at h ⊢
    linarith

theorem bounded (η : ℝ) (w : I → ℝ) (p : ∀ i, 0 < w i) (ls : List (I → ℝ))
    (ok : ∀ l ∈ ls, ∀ i, 0 ≤ l i ∧ l i ≤ 1) (i : I) :
    moment η w ls ≤ ls.length := by
  induction ls generalizing w with
  | nil => simp [moment]
  | cons l ls ih =>
    have a : avg w (fun j => l j^2) ≤ 1 := by
      rw [avg,div_le_iff₀ (positive p i).1,one_mul]
      refine sum_le_sum fun j _ => ?_
      have z := ok l (by simp) j
      exact mul_le_of_le_one_right (p j).le (by nlinarith)
    have h := ih (update η w l) (fun j => mul_pos (p j) (exp_pos _))
      (fun x hx => ok x (by simp [hx]))
    rw [moment,List.length_cons,Nat.cast_succ]; linarith

def rate (n t : ℕ) := √(2*log n / t)

theorem tuned (ls : List (I → ℝ)) (ok : ∀ l ∈ ls, ∀ i, 0 ≤ l i ∧ l i ≤ 1)
    (many : 1 < Fintype.card I) (i : I) :
    loss (rate (Fintype.card I) ls.length) (fun _ => 1) ls - expert i ls ≤
      √(2*log (Fintype.card I)*ls.length) := by
  by_cases empty : ls = []
  · simp [empty,loss,expert]
  let n := Fintype.card I
  let t := ls.length
  let η := rate n t
  have l : 0 < log n := log_pos (by exact_mod_cast many)
  have a : (0:ℝ) < t := by exact_mod_cast List.length_pos_iff.mpr empty
  have ep : 0 < η := sqrt_pos_of_pos (by positivity)
  have eq : η^2 * t = 2*log n := by
    unfold η rate
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ a.ne']
  have b := bounded η (fun _ => 1) (fun _ => by norm_num) ls ok i
  have h := regret ep.le (fun _ => 1) (fun _ => by norm_num) ls
    (fun x hx j => (ok x hx j).1) i
  have g : gap (fun _ : I => 1) i = log n := by simp [gap,mass,n]
  rw [g] at h
  have r : √(2*log n*t) = η*t := by
    rw [← eq,mul_assoc,← pow_two,← mul_pow,sqrt_sq (by positivity)]
  change _ ≤ √(2*log n*t)
  rw [r]
  apply le_of_mul_le_mul_left _ ep
  have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ η^2/2)
  change η * (loss η _ ls - _) ≤ η * (η*t)
  unfold t at *
  linarith

end
end AlgorithmAnalysis.Weights
