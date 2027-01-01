module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Weighted MAX-SAT. Each clause is normalized, with at most one
literal for any variable. Assignment mass is the product of Bernoulli
probabilities. Clauses need not be independent of each other. -/

@[expose] public section
namespace AlgorithmAnalysis.Rounding
open Finset Real
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype I] [Fintype C]

def coin (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (x : I → ℝ) (a : I → Bool) : ℝ := ∏ i, coin (x i) (a i)
def success (x : I → ℝ) (s : Finset I) (sign : I → Bool) :=
  1 - ∏ i ∈ s, (1-coin (x i) (sign i))

def sat (s : Finset I) (sign a : I → Bool) :=
  if ∃ i ∈ s, a i = sign i then (1:ℝ) else 0

theorem total (x : I → ℝ) : ∑ a, mass x a = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i b => coin (x i) b)]
  simp [coin]

theorem identity (x : I → ℝ) (s : Finset I) (sign : I → Bool) :
    ∑ a, mass x a * sat s sign a = success x s sign := by
  let g (i : I) (b : Bool) := if i ∈ s → b ≠ sign i then coin (x i) b else 0
  have point (i : I) : ∑ b, g i b = if i ∈ s then 1-coin (x i) (sign i) else 1 := by
    by_cases h : i ∈ s <;> cases v : sign i <;>
      simp [g,coin,h,v]
  have fail (a : I → Bool) : mass x a * sat s sign a = mass x a - ∏ i, g i (a i) := by
    unfold g sat
    rw [prod_ite_zero]
    by_cases h : ∃ i ∈ s, a i = sign i
    · obtain ⟨i,m,e⟩ := h
      have no : ¬ ∀ i ∈ (univ : Finset I), i ∈ s → a i ≠ sign i :=
        fun q => q i (mem_univ _) m e
      rw [ite_eq_left (show ∃ i ∈ s, a i = sign i from ⟨i,m,e⟩),ite_eq_right no]
      simp
    · have ok : ∀ i ∈ (univ : Finset I), i ∈ s → a i ≠ sign i :=
        fun i _ m e => h ⟨i,m,e⟩
      rw [ite_eq_right h,ite_eq_left ok]
      simp [mass]
  simp only [fail,sum_sub_distrib,total,← Fintype.prod_sum g,point,← prod_filter,success]
  simp

def Unit (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Relax (x : I → ℝ) (s : Finset I) (sign : I → Bool) (z : ℝ) :=
  0 ≤ z ∧ z ≤ 1 ∧ z ≤ ∑ i ∈ s, coin (x i) (sign i)

theorem chord (z : ℝ) (a : 0 ≤ z) (b : z ≤ 1) :
    exp (-z) ≤ (1-z) + z*exp (-1) := by
  have x := mul_le_mul_of_nonneg_left (add_one_le_exp z) (exp_pos (-z)).le
  have y := mul_le_mul_of_nonneg_left (add_one_le_exp (z-1)) (exp_pos (-z)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at x
  rw [← exp_add,show -z+(z-1) = -1 by ring] at y
  nlinarith [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_left y a]

omit [Fintype I] [DecidableEq I] in
theorem guarantee {x : I → ℝ} {s : Finset I} {sign : I → Bool} {z : ℝ}
    (u : Unit x) (lp : Relax x s sign z) :
    (1-exp (-1))*z ≤ success x s sign := by
  obtain ⟨a,b,c⟩ := lp
  have p := prod_le_prod₀ (s := s) (f := fun i => 1-coin (x i) (sign i))
    (g := fun i => exp (-(coin (x i) (sign i))))
    (by intro i _; have := u i; unfold coin; split <;> linarith)
    (by intro i _; linarith [add_one_le_exp (-(coin (x i) (sign i)))])
  rw [← exp_sum,sum_neg_distrib] at p
  have e := p.trans (exp_le_exp.mpr (neg_le_neg c))
  unfold success
  linarith [chord z a b]

def fair (_ : I) : ℝ := 1/2

omit [Fintype I] [DecidableEq I] in
theorem half (s : Finset I) (sign : I → Bool) :
    success fair s sign = 1-(1/2:ℝ)^s.card := by
  have e (i : I) : 1-coin (fair i) (sign i) = 1/2 := by
    cases h : sign i <;> norm_num [coin,fair]
  simp [success,e]

theorem constant : (5:ℝ)/8 ≤ 1 - exp (-1) := by
  rw [exp_neg,inv_eq_one_div]
  have a := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
  norm_num [sum_range_succ,Nat.factorial] at a
  have b : 1/exp 1 ≤ 3/8 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith
  linarith

omit [Fintype I] in
theorem mix {x : I → ℝ} {s : Finset I} {sign : I → Bool} {z : ℝ}
    (u : Unit x) (lp : Relax x s sign z) :
    3/4*z ≤ (success x s sign + success fair s sign)/2 := by
  rw [half]
  have a := lp.1
  have b := lp.2.1
  have c := lp.2.2
  by_cases big : 3 ≤ s.card
  · have q := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) big
    norm_num at q
    linarith [guarantee u lp,mul_le_mul_of_nonneg_right constant a]
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with e|e|e
  · rw [card_eq_zero.mp e] at c ⊢; simp [success] at c ⊢; linarith
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    simp [success] at c ⊢
    linarith
  · obtain ⟨i,j,h,rfl⟩ := card_eq_two.mp e
    rw [e]
    simp [success,h] at c ⊢
    let p := coin (x i) (sign i)
    let q := coin (x j) (sign j)
    have le : p+q ≤ 2 := by
      have w := u i
      have v := u j
      unfold p q coin; split <;> split <;> linarith
    have g : z ≤ p+q := c
    have w := mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 4-z-(p+q) by linarith)
    unfold p q at w
    nlinarith [sq_nonneg (coin (x i) (sign i)-coin (x j) (sign j)),
      mul_nonneg a (sub_nonneg.mpr b)]


variable (sets : C → Finset I) (sign : C → I → Bool) (w : C → ℝ)
def value (a : I → Bool) := ∑ j, w j * sat (sets j) (sign j) a
def expected (x : I → ℝ) := ∑ a, mass x a * value sets sign w a

theorem evaluation (x : I → ℝ) :
    expected sets sign w x = ∑ j, w j * success x (sets j) (sign j) := by
  unfold expected value
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← identity,mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem weighted (x : I → ℝ) (z : C → ℝ) (u : Unit x) (nonneg : ∀ j, 0 ≤ w j)
    (lp : ∀ j, Relax x (sets j) (sign j) (z j)) :
    (1-exp (-1))*(∑ j, w j*z j) ≤ expected sets sign w x ∧
    3/4*(∑ j, w j*z j) ≤ (expected sets sign w x + expected sets sign w fair)/2 := by
  rw [evaluation,evaluation,mul_sum,mul_sum,← sum_add_distrib,div_eq_mul_inv (∑ j, (w j * success x (sets j) (sign j) + w j * success fair (sets j) (sign j))),sum_mul]
  constructor
  · exact sum_le_sum fun j _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (guarantee u (lp j)) (nonneg j)
  · refine sum_le_sum fun j _ => ?_
    rw [mul_left_comm,← mul_add,← div_eq_mul_inv,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (mix u (lp j)) (nonneg j)

theorem exists_assignment (x : I → ℝ) (z : C → ℝ) (u : Unit x) (nonneg : ∀ j, 0 ≤ w j)
    (lp : ∀ j, Relax x (sets j) (sign j) (z j)) :
    ∃ a, 3/4*(∑ j, w j*z j) ≤ value sets sign w a := by
  obtain ⟨a,_,best⟩ := exists_max_image univ (value sets sign w) univ_nonempty
  have dom (p : I → ℝ) (h : Unit p) : expected sets sign w p ≤ value sets sign w a := by
    have pos (b : I → Bool) : 0 ≤ mass p b := by
      apply prod_nonneg
      intro i _
      have := h i
      unfold coin; split <;> linarith
    have v := sum_le_sum (s := univ) fun b m =>
      mul_le_mul_of_nonneg_left (best b m) (pos b)
    rw [← sum_mul,total,one_mul] at v
    exact v
  exact ⟨a,(weighted sets sign w x z u nonneg lp).2.trans
    (by linarith [dom x u,dom fair (by intro i; norm_num [fair])])⟩

end
end AlgorithmAnalysis.Rounding
