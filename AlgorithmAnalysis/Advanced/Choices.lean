module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Balanced allocations via the rank of the lighter sampled bin.
Only pairwise independence of the rank intervals used by the barriers
is required. All thresholds are rational and a common finite uniform
grid may include all endpoints for a fixed analysis. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Choices
open Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω]
variable {a b z : ℚ} {n k c t i : ℕ}

def avg (X : Ω → ℚ) := (∑ w, X w) / (Fintype.card Ω:ℚ)
def ind (P : Prop) : ℚ := if P then 1 else 0
def prob (E : Ω → Prop) := avg fun w => ind (E w)

theorem positive [Nonempty Ω] : 0 < (Fintype.card Ω:ℚ) := by exact_mod_cast Fintype.card_pos

theorem le_avg {X Y : Ω → ℚ} (h : ∀ w, X w ≤ Y w) : avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

theorem constant [Nonempty Ω] (a : ℚ) : avg (fun _ : Ω => a) = a := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm,mul_div_cancel_right₀ _ (positive (Ω:=Ω)).ne']

theorem union {E F G : Ω → Prop} (h : ∀ w, G w → E w ∨ F w) :
    prob G ≤ prob E + prob F := by
  unfold prob avg
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  specialize h w
  unfold ind
  split_ifs <;> first | norm_num1; done | tauto

theorem zero {E : Ω → Prop} (h : ∀ w, ¬ E w) : prob E = 0 := by
  simp [prob,ind,h,avg]

theorem markov {X : Ω → ℚ} (v : ∀ w, 0 ≤ X w) (E : Ω → Prop)
    (h : ∀ w, E w → a ≤ X w) : a*prob E ≤ avg X := by
  unfold prob avg
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  by_cases g : E w
  · simpa [ind,g] using h w g
  simpa [ind,g] using v w

def hits (f : ℕ → Ω → Prop) (m : ℕ) (w : Ω) := ∑ i∈range m, ind (f i w)
structure Coins (f : ℕ → Ω → Prop) (m : ℕ) (p : ℚ) : Prop where
  mean : ∀ i < m, prob (f i) = p
  pair : ∀ i < m, ∀ j < i, prob (fun w => f i w ∧ f j w) = p*p

theorem moments {f : ℕ → Ω → Prop} {m : ℕ} (h : Coins f m a) :
    avg (hits f m) = m*a ∧ avg (fun w => (hits f m w)^2) = m*a + m*((m:ℚ)-1)*a^2 := by
  induction m with
  | zero => simp [avg,hits]
  | succ m ih =>
    obtain ⟨u,v⟩ := ih ⟨fun i l => h.mean i (by omega),fun i l => h.pair i (by omega)⟩
    have g := h.mean m (by omega)
    have r : avg (fun w => ind (f m w) * hits f m w) = m*(a*a) := by
      unfold avg hits
      simp_rw [mul_sum]
      rw [sum_comm,div_eq_mul_inv,sum_mul]
      calc
        _ = ∑ _i∈range m, a*a := by
          apply sum_congr rfl
          intro i z
          rw [← h.pair m (by omega) i (mem_range.mp z)]
          unfold prob avg
          rw [div_eq_mul_inv]
          congr 1
          apply sum_congr rfl
          intro w _
          by_cases u : f m w <;> by_cases v : f i w <;> simp [ind,u,v]
        _ = _ := by simp
    have w (y : Ω) : hits f (m+1) y = hits f m y + ind (f m y) := sum_range_succ _ _
    constructor
    · unfold prob at g
      unfold avg at u g ⊢
      simp_rw [w]
      rw [sum_add_distrib,add_div,u,g,Nat.cast_succ]
      ring
    have e (y : Ω) : (hits f (m+1) y)^2 =
        (hits f m y)^2 + 2*(ind (f m y)*hits f m y) + ind (f m y) := by
      rw [w]; unfold ind; split <;> ring
    unfold prob at g
    unfold avg at v r g ⊢
    simp_rw [e]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_div,add_div,mul_div_assoc,v,r,g,Nat.cast_succ]
    ring


theorem tail [Nonempty Ω] {f : ℕ → Ω → Prop} {m : ℕ} (h : Coins f m a)
    (E : Ω → Prop) (d : ∀ w, E w → b^2 ≤ (hits f m w - m*a)^2) :
    b^2*prob E ≤ m*a := by
  obtain ⟨u,v⟩ := moments h
  refine (markov (X:=fun w => (hits f m w-m*a)^2) (fun w => sq_nonneg _) E d).trans ?_
  have l (X Y : Ω → ℚ) : avg (fun w => X w + Y w) = avg X+avg Y := by
    rw [avg,sum_add_distrib,add_div]; rfl
  have r (q : ℚ) (X : Ω → ℚ) : avg (fun w => q*X w) = q*avg X := by
    rw [avg,← mul_sum,mul_div_assoc]; rfl
  have e (w : Ω) : (hits f m w - m*a)^2 =
      (hits f m w)^2 + (-2*(m*a))*hits f m w + (m*a)^2 := by ring
  simp_rw [e]
  rw [l,l,constant,r,u,v]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (sq_nonneg a)]

def high (L : Fin n → ℕ) (k : ℕ) := (univ.filter fun j => k ≤ L j).card
def frac (L : Fin n → ℕ) (k : ℕ) := (high L k:ℚ)/n

/-- The minimum load among c uniform choices is at least k exactly
when all c hits are among the high bins. The uniform rank is measured
from the heavy end, so ties need no special cases. -/
structure Game (Ω : Type) (n c : ℕ) where
  pos : 0<n
  load : ℕ → Ω → Fin n → ℕ
  chosen : ℕ → Ω → Fin n
  rank : ℕ → Ω → ℚ
  initial : ∀ w j, load 0 w j = 0
  place : ∀ t w j, load (t+1) w j = load t w j + if j=chosen t w then 1 else 0
  lighter : ∀ t w k, k ≤ load t w (chosen t w) ↔ rank t w < frac (load t w) k ^ c
  nonneg : ∀ t w, 0 ≤ rank t w

variable (G : Game Ω n c)

omit [Fintype Ω] in
theorem conserved (w : Ω) (t : ℕ) : (∑ j, G.load t w j) = t := by
  induction t with
  | zero => simp [G.initial]
  | succ t ih => simp [G.place,sum_add_distrib,ih]

omit [Fintype Ω] in
theorem base (w : Ω) (k t : ℕ) : k * high (G.load t w) k ≤ t := by
  let L := G.load t w
  have v : (∑ j, if k ≤ L j then k else 0) ≤ ∑ j, L j := by
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at v
  exact v.trans_eq (conserved G w t)

omit [Fintype Ω] in
theorem increase (w : Ω) (k : ℕ) {s t : ℕ} (h : s≤t) :
    frac (G.load s w) k ≤ frac (G.load t w) k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j u
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2.trans ?_⟩
  exact (monotone_nat_of_le_succ (f:=fun i => G.load i w j)
    (by intro i; simp [G.place]) h)

omit [Fintype Ω] in
theorem step (w : Ω) (k t : ℕ) :
    (high (G.load (t+1) w) (k+1):ℚ) = high (G.load t w) (k+1) +
      ind (frac (G.load t w) (k+1)^c ≤ G.rank t w ∧ G.rank t w < frac (G.load t w) k^c) := by
  have q (L : Fin n → ℕ) : (high L (k+1):ℚ) = ∑ j, ind (k+1 ≤ L j) := by
    rw [high,← sum_boole]
    exact sum_congr rfl fun j _ => by by_cases h : k+1 ≤ L j <;> simp [h,ind]
  have e : (frac (G.load t w) (k+1)^c ≤ G.rank t w ∧ G.rank t w < frac (G.load t w) k^c)
       ↔ G.load t w (G.chosen t w) = k := by
    rw [← not_lt,← G.lighter,← G.lighter]
    omega
  rw [q,q,e]
  have r (j : Fin n) : ind (k+1 ≤ G.load (t+1) w j) =
      ind (k+1 ≤ G.load t w j) +
        if j=G.chosen t w then ind (G.load t w (G.chosen t w) = k) else 0 := by
    rw [G.place]
    by_cases g : j=G.chosen t w
    · subst j
      simp only [ite_true,ind]
      split_ifs <;> first | omega | norm_num1
    simp [g]
  simp only [r,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]


def block (G : Game Ω n c) (t : ℕ) (a b : ℚ) (i : ℕ) (w : Ω) :=
  a ≤ G.rank (t+i) w ∧ G.rank (t+i) w < b

omit [Fintype Ω] in
theorem upper_hit (w : Ω) (k : ℕ) (g : frac (G.load n w) k ≤ a) :
    (high (G.load n w) (k+1):ℚ) ≤ hits (block G 0 0 (a^c)) n w := by
  suffices ∀ m ≤ n, (high (G.load m w) (k+1):ℚ) ≤ hits (block G 0 0 (a^c)) m w from
    this n le_rfl
  intro m u
  induction m with
  | zero => simp [high,G.initial,hits]
  | succ m ih =>
    rw [step,hits,sum_range_succ]
    apply add_le_add (ih (by omega))
    have l := (increase G w k (show m ≤ n by omega)).trans g
    have p := pow_le_pow_left₀ (show 0 ≤ frac (G.load m w) k by unfold frac; positivity) l c
    simp only [ind,block,zero_add]
    split
    next h => rw [ite_eq_left ⟨G.nonneg _ _,h.2.trans_le p⟩]
    split <;> norm_num

omit [Fintype Ω] in
theorem lower_hit (w : Ω) (k t m : ℕ) (g : a ≤ frac (G.load t w) k)
    (u : frac (G.load (t+m) w) (k+1) < b) (v : 0≤a) :
    hits (block G t (b^c) (a^c)) m w < b*n := by
  have r : ∀ j≤m, hits (block G t (b^c) (a^c)) j w ≤ high (G.load (t+j) w) (k+1) := by
    intro j h
    induction j with
    | zero => simp [hits]
    | succ j ih =>
      rw [hits,sum_range_succ,← Nat.add_assoc,step]
      apply add_le_add (ih (by omega))
      have l := g.trans (increase G w k (show t≤t+j by omega))
      have z := (increase G w (k+1) (show t+j ≤ t+m by omega)).trans u.le
      have x := pow_le_pow_left₀ (show 0≤frac (G.load (t+j) w) (k+1) by unfold frac; positivity) z c
      have aux (P Q : Prop) (e : P → Q) : ind P ≤ ind Q := by
        unfold ind; split_ifs <;> first | norm_num1; done | tauto
      exact aux _ _ (fun w => ⟨x.trans w.1,w.2.trans_le (pow_le_pow_left₀ v l c)⟩)
  exact (r m le_rfl).trans_lt ((div_lt_iff₀ (show 0<(n:ℚ) by exact_mod_cast G.pos)).mp u)

variable [Nonempty Ω]
theorem lower_layer (k t m : ℕ) (v : 0≤a)
    (coin : Coins (block G t (b^c) (a^c)) m (a^c-b^c))
    (ample : 2*(b*n) ≤ m*(a^c-b^c)) (p : 0<b*n) :
    prob (fun w => frac (G.load (t+m) w) (k+1) < b) ≤
    prob (fun w => frac (G.load t w) k < a) + 2/(b*n) := by
  let Y := block G t (b^c) (a^c)
  let E := fun w => hits Y m w < b*n
  let μ := m*(a^c-b^c)
  have u : 2*(b*n) ≤ μ := ample
  have d := tail (b:=μ/2) coin E (by
    intro w e
    change hits Y m w < b*n at e
    change (μ/2)^2 ≤ (hits Y m w-μ)^2
    nlinarith [sq_le_sq₀ (show 0≤μ/2 by linarith) (show 0≤μ-hits Y m w by linarith) |>.mpr
      (show μ/2 ≤ μ-hits Y m w by linarith)])
  refine (union (E:=fun w => frac (G.load t w) k < a) (F:=E) (fun w e => ?_)).trans
    (add_le_add le_rfl ?_)
  · exact or_iff_not_imp_left.mpr fun x => lower_hit G w k t m (le_of_not_gt x) e v
  have L : 0<μ := by linarith
  have R : prob E ≤ 4/μ := by
    apply (le_div_iff₀ L).mpr
    apply le_of_mul_le_mul_left _ L
    change (μ/2)^2*prob E ≤ μ at d
    nlinarith
  exact R.trans ((div_le_div_iff₀ L p).mpr (by linarith))


def barrier (q : ℚ) (c : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => q*(barrier q c i)^c

theorem single (a : ℚ) (i : ℕ) : barrier a 1 i = a^i := by
  induction i with
  | zero => simp [barrier]
  | succ i ih => rw [barrier,ih,pow_one,pow_succ']

theorem double (a : ℚ) (i : ℕ) : barrier a 2 i = a^(2^i-1) := by
  induction i with
  | zero => simp [barrier]
  | succ i ih =>
    rw [barrier,ih,← pow_mul,← pow_succ',pow_succ (2:ℕ)]
    have : 0 < (2:ℕ)^i := by positivity
    congr 1; omega

theorem bounds (u : 0<a) (v : a≤1/2) (i c : ℕ) :
    0 < barrier a c i ∧ barrier a c i ≤ 1 := by
  induction i with
  | zero => simp [barrier]
  | succ i ih =>
    rw [barrier]
    exact ⟨mul_pos u (pow_pos ih.1 _), (mul_le_of_le_one_right u.le
      (pow_le_one₀ ih.1.le ih.2)).trans (by linarith)⟩

def layers (G : Game Ω n c) (m : ℕ) (a : ℚ) (k : ℕ) :=
  ∀ i < k, Coins (block G (i*m) ((barrier a c (i+1))^c) ((barrier a c i)^c)) m
    ((barrier a c i)^c - (barrier a c (i+1))^c)

theorem lower {m : ℕ} (u : 0<a) (v : a≤1/2) (b : 4*a*n ≤ m)
    (p : 1≤c) (coin : layers G m a k) :
    prob (fun w => frac (G.load (k*m) w) k < barrier a c k) ≤
      2*k/(barrier a c k*n) := by
  have N : (0:ℚ)<n := by exact_mod_cast G.pos
  induction k with
  | zero =>
    rw [zero]
    · simp
    intro w
    simp [barrier,frac,high,div_self N.ne']
  | succ k ih =>
    let A := barrier a c k
    let B := barrier a c (k+1)
    obtain ⟨l,h⟩ := bounds u v k c
    obtain ⟨q,r⟩ := bounds u v (k+1) c
    have x : A^c ≤ A := pow_le_of_le_one l.le h (by omega)
    have y : B^c ≤ B := pow_le_of_le_one q.le r (by omega)
    have e : B = a*A^c := by simp only [B,A,barrier]
    have f : B≤A^c := by rw [e]; exact mul_le_of_le_one_left (pow_nonneg l.le _) (by linarith)
    have g : 2*(B*n) ≤ m*(A^c-B^c) := by
      have d : 2*B ≤ A^c := by
        rw [e,← mul_assoc]
        exact mul_le_of_le_one_left (pow_nonneg l.le _) (by linarith)
      have w := mul_le_mul_of_nonneg_right b (show 0≤A^c from pow_nonneg l.le _)
      nlinarith [mul_nonneg (show 0 ≤ (m:ℚ) by positivity)
        (show 0≤A^c-2*B^c by linarith),congrArg (· * (n:ℚ)) e]
    have z := lower_layer G k (k*m) m l.le (coin k (by omega)) g (mul_pos q N)
    rw [Nat.succ_mul]
    refine z.trans ((add_le_add (ih (fun i h => coin i (by omega))) le_rfl).trans ?_)
    have w : 2*(k:ℚ)/(A*n) ≤ 2*k/(B*n) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos q N) (by gcongr; exact f.trans x)
    apply (add_le_add w le_rfl).trans
    rw [← add_div,Nat.cast_succ,mul_add,mul_one]

theorem lower_max {m : ℕ} (u : 0<a) (v : a≤1/2) (b : 4*a*n ≤ m)
    (p : 1≤c) (coin : layers G m a k) (size : k*m ≤ n) :
    prob (fun w => high (G.load n w) k = 0) ≤ 2*k/(barrier a c k*n) := by
  refine (le_avg (X:=fun w => ind (high (G.load n w) k = 0))
    (Y:=fun w => ind (frac (G.load (k*m) w) k < barrier a c k)) ?_).trans
    (lower G u v b p coin)
  intro w
  have e := increase G w k size
  by_cases r : high (G.load n w) k = 0
  · have y : frac (G.load n w) k = 0 := by simp [frac,r]
    have z := (e.trans_eq y).trans_lt (bounds u v k c).1
    simp [ind,r,z]
  simp only [ind,ite_eq_right r]
  split <;> norm_num


def ceiling (k : ℕ) : ℚ := (1/2) * (1/2:ℚ)^(2^k)

theorem decline (k : ℕ) : ceiling (k+1) = 2*(ceiling k)^2 := by
  unfold ceiling
  rw [pow_succ,pow_mul]
  ring

section
variable (J : Game Ω n 2)

def uniformAt (J : Game Ω n 2) (a : ℚ) := Coins (block J 0 0 (a^2)) n (a^2)

theorem upper (M : ℚ) (p : 0<M) (h : ∀ i<k, uniformAt J (ceiling i) ∧ M ≤ n*ceiling i^2) :
    prob (fun w => ceiling k < frac (J.load n w) (4+k)) ≤ k/M := by
  have N : 0 < (n:ℚ) := by exact_mod_cast J.pos
  induction k with
  | zero =>
    rw [zero]
    · simp
    intro w
    have q : 4*(high (J.load n w) 4:ℚ) ≤ n := by exact_mod_cast base J w 4 n
    change ¬ceiling 0 < frac (J.load n w) 4
    rw [not_lt,frac,div_le_iff₀ N]
    norm_num [ceiling]
    linarith
  | succ k ih =>
    let Y := block J 0 0 (ceiling k^2)
    let μ := n * ceiling k^2
    let E := fun w => 2*μ < hits Y n w
    obtain ⟨g,l⟩ := h k (by omega)
    have u : 0 < μ := p.trans_le l
    have f := tail (b:=μ) g E (by
      intro w a
      change 2*μ < hits Y n w at a
      exact pow_le_pow_left₀ u.le (show μ ≤ hits Y n w - μ by linarith) _)
    have b : prob E ≤ 1/M := by
      have r : prob E ≤ 1/μ := by
        rw [le_div_iff₀ u]
        apply le_of_mul_le_mul_left _ u
        change μ^2*prob E ≤ μ at f
        nlinarith
      exact r.trans (one_div_le_one_div_of_le p l)
    refine (union (E:=fun w => ceiling k < frac (J.load n w) (4+k)) (F:=E)
      (fun w e => ?_)).trans ((add_le_add (ih (fun i v => h i (by omega))) b).trans ?_)
    · apply or_iff_not_imp_left.mpr
      intro q
      have y := upper_hit J w (4+k) (le_of_not_gt q)
      apply LT.lt.trans_le _ y
      rw [decline,← Nat.add_assoc,frac,lt_div_iff₀ N] at e
      exact (show 2*μ=2*ceiling k^2*n by dsimp [μ]; ring).trans_lt e
    rw [← add_div,Nat.cast_succ]

omit [Nonempty Ω] in
theorem final_step (k : ℕ) (g : uniformAt J a) (p : 0<b) :
    prob (fun w => b < (high (J.load n w) (k+1):ℚ)) ≤
      prob (fun w => a < frac (J.load n w) k) + n*a^2/b := by
  let Y := block J 0 0 (a^2)
  let E := fun w => b < hits Y n w
  have L : prob E ≤ n*a^2/b := by
    rw [le_div_iff₀ p,mul_comm]
    refine (markov (X:=hits Y n) ?_ E (fun _ h => le_of_lt h)).trans_eq (moments g).1
    intro w
    apply sum_nonneg
    intro i _
    unfold ind
    split <;> norm_num
  refine (union (E:=fun w => a < frac (J.load n w) k) (F:=E)
    (fun w e => ?_)).trans (add_le_add le_rfl L)
  exact or_iff_not_imp_left.mpr fun z => e.trans_le (upper_hit J w k (le_of_not_gt z))

theorem two_max (M : ℚ) (p : 0<M) (h : ∀ i<k, uniformAt J (ceiling i) ∧ M ≤ n*ceiling i^2)
    (g : uniformAt J (ceiling k)) (u : uniformAt J z) (v : 0 < z) :
    prob (fun w => 0 < high (J.load n w) (4+k+2)) ≤ k/M + ceiling k^2/z + n*z^2 := by
  have N : 0 < (n:ℚ) := by exact_mod_cast J.pos
  let E := fun w => z < frac (J.load n w) (4+k+1)
  have e : prob E ≤ k/M + ceiling k^2/z := by
    have f := final_step J (4+k) g (mul_pos v N)
    have y : (n:ℚ)*ceiling k^2/(z*n)=ceiling k^2/z := by field_simp
    rw [y] at f
    simp only [E,frac,lt_div_iff₀ N]
    exact f.trans (add_le_add (upper J M p h) le_rfl)
  let Y := block J 0 0 (z^2)
  let F := fun w => 1 ≤ hits Y n w
  have l : prob F ≤ n*z^2 := by
    rw [← one_mul (prob F)]
    refine (markov (X:=hits Y n) ?_ F (fun _ a => a)).trans_eq (moments u).1
    intro w
    apply sum_nonneg
    intro i _
    unfold ind
    split <;> norm_num
  refine (union (E:=E) (F:=F) (fun w a => ?_)).trans (add_le_add e l)
  apply or_iff_not_imp_left.mpr
  intro j
  exact (show (1:ℚ) ≤ high (J.load n w) (4+k+1+1) by exact_mod_cast a).trans
    (upper_hit J w _ (le_of_not_gt j))

end


omit [Nonempty Ω] in
theorem union_many {I : Type} (S : Finset I) (F : I → Ω → Prop) (E : Ω → Prop)
    (w : ∀ x, E x → ∃ i∈S, F i x) : prob E ≤ ∑ i∈S, prob (F i) := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    have h : ∀ x, ¬E x := by simpa using w
    simp [zero h]
  | @insert i S h ih =>
    rw [sum_insert h]
    refine (union (E:=F i) (F:=fun x => ∃ j∈S, F j x) (fun x e => ?_)).trans
      (add_le_add le_rfl (ih _ fun _ => id))
    obtain ⟨j,g,v⟩ := w x e
    rcases mem_insert.mp g with rfl|g
    · exact .inl v
    exact .inr ⟨j,g,v⟩

omit [Fintype Ω] [Nonempty Ω] in
theorem arrivals (w : Ω) (j : Fin n) (t : ℕ) :
    G.load t w j = ((range t).filter fun i => G.chosen i w = j).card := by
  induction t with
  | zero => simp [G.initial]
  | succ t ih =>
    rw [G.place,ih,range_add_one]
    by_cases h : j=G.chosen t w
    · simp [h,filter_insert]
    simp [filter_insert,Ne.symm h,h]

omit [Nonempty Ω] in
theorem one_max (J : Game Ω n 1) (k : ℕ)
    (uniform : ∀ j : Fin n, ∀ S ∈ (range n).powersetCard k,
      prob (fun w => ∀ i ∈ S, J.chosen i w = j) = (1/(n:ℚ))^k) :
    prob (fun w => 0 < high (J.load n w) k) ≤ (n:ℚ) / k.factorial := by
  have N : 0 < (n:ℚ) := by exact_mod_cast J.pos
  refine (union_many univ (fun j w => k ≤ J.load n w j) _ (fun w h => ?_)).trans ?_
  · obtain ⟨j,g⟩ := card_pos.mp h
    exact ⟨j,mem_univ _,(mem_filter.mp g).2⟩
  calc
    _ ≤ ∑ _j : Fin n, (n.choose k:ℚ)*(1/(n:ℚ))^k := by
      apply sum_le_sum
      intro j _
      refine (union_many ((range n).powersetCard k)
        (fun S w => ∀ i∈S, J.chosen i w = j) _ (fun w e => ?_)).trans ?_
      · rw [arrivals] at e
        obtain ⟨S,g,h⟩ := exists_subset_card_eq e
        exact ⟨S,mem_powersetCard.mpr ⟨g.trans (filter_subset ..),h⟩,fun i r =>
          (mem_filter.mp (g r)).2⟩
      exact (sum_congr rfl (uniform j)).le.trans_eq (by simp [card_powersetCard])
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have l := Nat.choose_le_pow_div (α:=ℚ) k n
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l
        (show 0≤(1/(n:ℚ))^k by positivity)) N.le).trans
      rw [div_pow,one_pow]
      apply le_of_eq
      field_simp

def probes (c n : ℕ) := ∑ _i∈range n, c

omit [Fintype Ω] [Nonempty Ω] in
theorem mean_and_cost (w : Ω) :
    (∑ j, (G.load n w j:ℚ))/n = 1 ∧ probes c n = c*n := by
  have p : (n:ℚ) ≠ 0 := by exact_mod_cast G.pos.ne'
  rw [← Nat.cast_sum,conserved,div_self p]
  simp [probes,mul_comm]

end AlgorithmAnalysis.Choices
