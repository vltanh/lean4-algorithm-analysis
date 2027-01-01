module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Johnson--Lindenstrauss with independent fair signs. Averaging one
sign at a time gives both tails directly from a cosh inequality. -/
namespace AlgorithmAnalysis.Projection
noncomputable section
open Real Finset
variable {α β : Type} {d k : ℕ}

structure Law (α : Type) where
  avg : (α → ℝ) → ℝ
  constant : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun i => f i + g i) = avg f + avg g
  scale : ∀ c f, avg (fun i => c * f i) = c * avg f
  mono : ∀ {f g}, (∀ i, f i ≤ g i) → avg f ≤ avg g

def coin : Law ℝ where
  avg f := (f 1+f (-1))/2
  constant _ := by ring
  add _ _ := by ring
  scale _ _ := by ring
  mono h := by linarith [h 1,h (-1)]

def pure (x : α) : Law α where
  avg f := f x
  constant _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def cons (p : Law α) (q : Law (Fin d → α)) : Law (Fin (d+1) → α) where
  avg f := q.avg fun xs => p.avg fun x => f (Fin.cons x xs)
  constant c := by simp only [p.constant,q.constant]
  add f g := by simp only [p.add,q.add]
  scale c f := by simp only [p.scale,q.scale]
  mono h := q.mono fun xs => p.mono fun x => h (Fin.cons x xs)

def iid (p : Law α) : (d : ℕ) → Law (Fin d → α)
  | 0 => pure Fin.elim0
  | d+1 => cons p (iid p d)

theorem linear (p : Law α) (s : Finset β) (f : β → α → ℝ) :
    p.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.constant]
  | @insert a s e ih => simp only [sum_insert e,p.add,ih]

abbrev Vec (d : ℕ) := Fin d → ℝ
def norm2 (v : Vec d) := ∑ i, v i ^ 2
def dot (v w : Vec d) := ∑ i, v i * w i
def tail (v : Vec (d+1)) : Vec d := fun i => v i.succ

theorem norm_nn (v : Vec d) : 0 ≤ norm2 v := sum_nonneg fun _ _ => sq_nonneg _

theorem sum_step (v : Vec (d+1)) : norm2 v = v 0 ^ 2 + norm2 (tail v) :=
  Fin.sum_univ_succ _

theorem dot_step (v : Vec (d+1)) (z : ℝ) (w : Vec d) :
    dot v (Fin.cons z w) = v 0*z+dot (tail v) w := by
  simp [dot,Fin.sum_univ_succ,tail]

theorem two (a b t : ℝ) :
    coin.avg (fun z => exp (t*(a*z+b)^2)) ≤
      exp (t*a^2)*exp ((t+2*t^2*a^2)*b^2) := by
  calc
    _ = exp (t*(a^2+b^2))*cosh (2*t*a*b) := by
      simp only [coin,Real.cosh_eq]
      rw [← mul_div_assoc,mul_add,← exp_add,← exp_add]
      congr 2 <;> ring_nf
    _ ≤ exp (t*(a^2+b^2))*exp ((2*t*a*b)^2/2) :=
      mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem shrink (s u t : ℝ) (a : 0 ≤ s) (b : 0 ≤ u) (e : |t| *(s+u) ≤ 1/4) :
    |t+2*t^2*s| *u ≤ 1/4 ∧
    t*s+((t+2*t^2*s)*u+2*(t+2*t^2*s)^2*u^2) ≤ t*(s+u)+2*t^2*(s+u)^2 := by
  have p : 2*|t| *u ≤ 1/2 := by nlinarith [mul_nonneg (abs_nonneg t) a]
  have j : |t+2*t^2*s| *u ≤ |t| *(u+s/2) := by
    have l := mul_le_mul_of_nonneg_right (abs_add_le t (2*t^2*s)) b
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*t^2*s)] at l
    have w := mul_le_mul_of_nonneg_right p (show 0 ≤ |t| *s by positivity)
    rw [show 2*|t| *u*(|t| *s) = 2*t^2*s*u by rw [show t^2 = |t|^2 by simp]; ring] at w
    linarith
  have z := pow_le_pow_left₀ (show 0 ≤ |t+2*t^2*s| *u by positivity) j 2
  rw [mul_pow,mul_pow (|t|),sq_abs,sq_abs] at z
  refine ⟨by nlinarith [mul_nonneg (abs_nonneg t) a],?_⟩
  linarith [show 0 ≤ t^2*s^2 by positivity]

theorem row (v : Vec d) (t : ℝ) (h : |t| *norm2 v ≤ 1/4) :
    (iid coin d).avg (fun w => exp (t*(dot v w)^2)) ≤
      exp (t*norm2 v + 2*t^2*(norm2 v)^2) := by
  induction d generalizing t with
  | zero => simp [iid,pure,dot,norm2]
  | succ d ih =>
    rw [sum_step] at h ⊢
    obtain ⟨a,b⟩ := shrink _ _ _ (sq_nonneg _) (norm_nn _) h
    let q := iid coin d
    let t' := t+2*t^2*(v 0)^2
    calc
      _ ≤ q.avg (fun w => exp (t*(v 0)^2) * exp (t'*(dot (tail v) w)^2)) := by
        simp only [iid,cons,dot_step]
        exact q.mono fun w => two _ _ _
      _ ≤ exp (t*(v 0)^2) * exp (t'*norm2 (tail v) + 2*t'^2*(norm2 (tail v))^2) := by
        rw [q.scale]
        exact mul_le_mul_of_nonneg_left (ih (tail v) _ a) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr b


abbrev Signs (d k : ℕ) := Fin k → Vec d
def law (d k : ℕ) := iid (iid coin d) k
def energy (v : Vec d) (A : Signs d k) := ∑ i, dot v (A i) ^ 2
def project (A : Signs d k) (x : Vec d) : Vec k := fun i => dot x (A i)/√(k:ℝ)

theorem difference (A : Signs d k) (x y : Vec d) :
    project A x - project A y = project A (x-y) := by
  funext i
  simp [project,dot,sub_mul,sum_sub_distrib,sub_div]

theorem length (A : Signs d k) (x : Vec d) :
    norm2 (project A x) = energy x A / k := by
  simp only [norm2,project,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg k),energy,div_eq_mul_inv,Finset.sum_mul]

theorem zero {x : Vec d} (h : norm2 x = 0) (A : Signs d k) : energy x A = 0 := by
  have a : ∀ i, x i = 0 := by
    intro i
    have p : x i ^ 2 ≤ norm2 x :=
      single_le_sum (f:=fun i => x i^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith
  simp [energy,dot,a]

theorem matrix (v : Vec d) (t : ℝ) (h : |t| * norm2 v ≤ 1/4) (k : ℕ) :
    (law d k).avg (fun A => exp (t * energy v A)) ≤
      exp (k*(t*norm2 v+2*t^2*norm2 v^2)) := by
  induction k with
  | zero => simp [law,iid,pure,energy]
  | succ k ih =>
    let f := fun w => exp (t*dot v w^2)
    let g := fun A : Signs d k => exp (t*energy v A)
    let p := iid coin d
    let q := law d k
    have eq (A : Signs d k) (w : Vec d) :
        exp (t*energy v (Fin.cons w A : Signs d (k+1))) = g A * f w := by
      simp [energy,Fin.sum_univ_succ,f,g,← exp_add]; ring_nf
    change q.avg (fun A => p.avg (fun w => exp (t*energy v (Fin.cons w A : Signs d (k+1))))) ≤ _
    simp only [eq,p.scale]
    have e : q.avg (fun A => g A * p.avg f) = p.avg f * q.avg g := by
      simp only [mul_comm (g _),q.scale]
    rw [e,Nat.cast_succ,add_mul,one_mul,exp_add,mul_comm (p.avg f)]
    have nn : 0 ≤ p.avg f := by
      rw [← p.constant 0]
      exact p.mono fun i => (exp_pos _).le
    exact mul_le_mul ih (row _ _ h) nn (exp_pos _).le

def witness (v : Vec d) (ε t : ℝ) (A : Signs d k) :=
  exp (-(t*k*norm2 v) - k*ε^2/4) * exp (t * energy v A)

theorem witness_mean (v : Vec d) (ε t : ℝ) (k : ℕ)
    (h : |t| *norm2 v ≤ 1/4) (p : (t*norm2 v)^2 = (ε/4)^2) :
    (law d k).avg (witness v ε t) ≤ exp (-(k:ℝ)*ε^2/8) := by
  unfold witness
  rw [(law d k).scale]
  apply (mul_le_mul_of_nonneg_left (matrix _ _ h k) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linear_combination (2*(k:ℝ))*p

def error (v : Vec d) (ε : ℝ) (A : Signs d k) : ℝ :=
  if |norm2 (project A v)-norm2 v| ≤ ε*norm2 v then 0 else 1

theorem fixed (v : Vec d) {ε : ℝ} (a : 0 < ε) (b : ε ≤ 1) (kp : 0 < k) :
    (law d k).avg (error v ε) ≤ 2 * exp (-(k:ℝ)*ε^2/8) := by
  rcases (norm_nn v).eq_or_lt with z|z
  · have h : error v ε (k:=k) = fun _ => 0 := by
      funext A; simp [error,length,zero z.symm,z.symm]
    rw [h,(law d k).constant]
    positivity
  let t := ε/(4*norm2 v)
  have tp : 0 < t := by unfold t; positivity
  have te : t * norm2 v = ε/4 := by unfold t; field_simp
  have room : |t| *norm2 v ≤ 1/4 := by rw [abs_of_pos tp,te]; linarith
  have f := witness_mean v ε t k room (by rw [te])
  have g := witness_mean v ε (-t) k (by rw [abs_neg]; exact room) (by rw [neg_mul,te,neg_sq])
  have k0 := Nat.cast_pos (α:=ℝ) |>.mpr kp
  have u (A : Signs d k) : error v ε A ≤ witness v ε t A + witness v ε (-t) A := by
    unfold error witness
    rw [← exp_add,← exp_add]
    split
    · positivity
    · next e =>
      rw [length,abs_le] at e
      have eq : t*(ε*norm2 v*(k:ℝ)) = k*ε^2/4 := by
        linear_combination (ε*(k:ℝ))*te
      rcases not_and_or.mp e with l|r
      · have d : energy v A < (norm2 v - ε*norm2 v)*k :=
          (div_lt_iff₀ k0).mp (by linarith)
        apply le_add_of_nonneg_of_le (exp_pos _).le
        rw [one_le_exp_iff]
        linarith [mul_lt_mul_of_pos_left d tp]
      · have d : (norm2 v + ε*norm2 v)*k < energy v A :=
          (lt_div_iff₀ k0).mp (by linarith)
        apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [one_le_exp_iff]
        linarith [mul_lt_mul_of_pos_left d tp]
  apply ((law d k).mono u).trans
  rw [(law d k).add,two_mul]
  exact add_le_add f g


variable {n : ℕ}
def Good (x : Fin n → Vec d) (ε : ℝ) (A : Signs d k) :=
  ∀ i j, |norm2 (project A (x i)-project A (x j)) - norm2 (x i-x j)| ≤ ε*norm2 (x i-x j)

open scoped Classical in
def failure (x : Fin n → Vec d) (ε : ℝ) (A : Signs d k) : ℝ :=
  if Good x ε A then 0 else 1

theorem flip (x y : Vec d) : norm2 (x-y) = norm2 (y-x) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

def pairs (n : ℕ) := (univ : Finset (Fin n)).offDiag

theorem cover (x : Fin n → Vec d) (ε : ℝ) (A : Signs d k) :
    2*failure x ε A ≤ ∑ e ∈ pairs n, error (x e.1-x e.2) ε A := by
  classical
  let f (e : Fin n × Fin n) := error (x e.1-x e.2) ε A
  have nn (i) : 0 ≤ f i := by unfold f error; split <;> norm_num
  unfold failure
  split
  · simp only [mul_zero]
    exact sum_nonneg fun i _ => nn i
  · next h =>
    unfold Good at h
    push Not at h
    obtain ⟨i,j,p⟩ := h
    have ne : i≠j := by
      rintro rfl
      simp [norm2] at p
    have q : f (i,j) = 1 := by simp [f,error,← difference,not_le.mpr p]
    have r : f (j,i) = 1 := by
      simp only [f,error,← difference]
      rw [flip (x j) (x i),flip (project A (x j)) (project A (x i)),ite_eq_right (not_le.mpr p)]
    have m : (i,j) ∈ pairs n := by simp [pairs,ne]
    have w : (j,i) ∈ (pairs n).erase (i,j) := by simp [pairs,ne,ne.symm]
    change _ ≤ ∑ e ∈ pairs n, f e
    rw [← add_sum_erase _ _ m,q]
    have := single_le_sum (f:=f) (fun i _ => nn i) w
    linarith

theorem simultaneous (x : Fin n → Vec d) {ε : ℝ} (a : 0 < ε) (b : ε ≤ 1) (kp : 0 < k) :
    (law d k).avg (failure x ε) ≤ (n*(n-1) : ℕ)*exp (-(k:ℝ)*ε^2/8) := by
  let p := law d k
  let f (e : Fin n × Fin n) := error (k:=k) (x e.1-x e.2) ε
  have u := p.mono (fun A => cover x ε A)
  rw [p.scale,linear p (pairs n) f] at u
  have w : (∑ e ∈ pairs n, p.avg (f e)) ≤ ∑ _e ∈ pairs n, 2*exp (-(k:ℝ)*ε^2/8) :=
    sum_le_sum fun _ _ => fixed _ a b kp
  have e : (pairs n).card = n*(n-1) := by simp [pairs,offDiag_card,Nat.mul_sub]
  rw [sum_const,e,nsmul_eq_mul] at w
  change p.avg _ ≤ _
  linarith

def dimension (n : ℕ) (ε δ : ℝ) :=
  max 1 ⌈8*Real.log (((n*(n-1) : ℕ) : ℝ)/δ)/ε^2⌉₊

theorem jl (x : Fin n → Vec d) {ε δ : ℝ} (a : 0 < ε) (b : ε ≤ 1) (p : 0 < δ)
    (room : dimension n ε δ ≤ k) : (law d k).avg (failure x ε) ≤ δ := by
  obtain ⟨kp,q⟩ := max_le_iff.mp room
  apply (simultaneous x a b kp).trans
  by_cases e : n*(n-1) = 0
  · simp [e,p.le]
  have pos : (0:ℝ) < (n*(n-1) : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  have s := (Nat.ceil_le.mp q)
  rw [div_le_iff₀ (by positivity : 0 < ε^2)] at s
  rw [show -(k:ℝ)*ε^2/8 = -((k:ℝ)*ε^2/8) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),mul_comm δ,← div_le_iff₀ p,← log_le_iff_le_exp (by positivity)]
  linarith

end
end AlgorithmAnalysis.Projection
