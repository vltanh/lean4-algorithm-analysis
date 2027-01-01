module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-! A finite-horizon Moser--Tardos bound via commuting resampling
operators. A killed kernel applies the resampling law on the bad
event and vanishes off that event. Neighborhoods include the event. -/
@[expose] public noncomputable section
namespace AlgorithmAnalysis.Resample
open Finset
variable {ι Ω : Type} [DecidableEq ι]
abbrev Pay (Ω : Type) := Ω → ℝ

structure System (ι Ω : Type) [DecidableEq ι] where
  N : ι → Finset ι
  self : ∀ i, i ∈ N i
  symm : ∀ i j, i ∈ N j ↔ j ∈ N i
  K : ι → Pay Ω → Pay Ω
  zero : ∀ i, K i 0 = 0
  add : ∀ i f g, K i (f+g) = K i f + K i g
  mono : ∀ i, Monotone (K i)
  sub : ∀ i, K i 1 ≤ 1
  commute : ∀ i j, i ∉ N j → ∀ f, K i (K j f) = K j (K i f)

variable (M : System ι Ω)

/-- Sum over traces shorter than d. All maximal events must be in S.
The set R restricts which predecessors may be introduced. -/
def series (R : Finset ι) (d : ℕ) (S : Finset ι) (f : Pay Ω) : Pay Ω :=
  if _e : d=0 then 0
  else if h : S.Nonempty then
    let i := h.choose
    series R d (S.erase i) f + series R (d-1) (S ∪ (M.N i ∩ R)) (M.K i f)
  else f
termination_by (d,S.card)
decreasing_by
  · exact Prod.Lex.right _ (card_erase_lt_of_mem h.choose_spec)
  · exact Prod.Lex.left _ _ (by omega)

@[simp] theorem nil (R S : Finset ι) (f : Pay Ω) : series M R 0 S f = 0 := by
  rw [series]; simp

@[simp] theorem empty (R : Finset ι) (d : ℕ) (f : Pay Ω) :
    series M R (d+1) ∅ f = f := by rw [series]; simp

theorem expand (R : Finset ι) (d : ℕ) (S : Finset ι) (i : ι) (m : i ∈ S) (s : S ⊆ R) (f : Pay Ω) :
    series M R (d+1) S f = series M R (d+1) (S.erase i) f +
      series M R d (S ∪ (M.N i ∩ R)) (M.K i f) := by
  have h : S.Nonempty := ⟨i,m⟩
  let j := h.choose
  have l : j ∈ S := h.choose_spec
  have eq : series M R (d+1) S f = series M R (d+1) (S.erase j) f +
      series M R d (S ∪ (M.N j ∩ R)) (M.K j f) := by
    rw [series]
    simp [h,j]
  by_cases e : i=j
  · rwa [e]
  have a := expand R d (S.erase j) i (mem_erase.mpr ⟨e,m⟩) ((erase_subset _ _).trans s) f
  have b := expand R d (S.erase i) j (mem_erase.mpr ⟨Ne.symm e,l⟩) ((erase_subset _ _).trans s) f
  rw [eq,a,b,erase_right_comm]
  by_cases u : i ∈ M.N j ∩ R
  · have v : j ∈ M.N i ∩ R := by
      refine mem_inter.mpr ⟨(M.symm _ _).mp (mem_inter.mp u).1,?_⟩
      exact s l
    rw [show S.erase j ∪ (M.N i ∩ R) = S ∪ (M.N i ∩ R) by ext; grind,
        show S.erase i ∪ (M.N j ∩ R) = S ∪ (M.N j ∩ R) by ext; grind]
    abel
  cases hd : d with
  | zero => simp
  | succ d =>
    have v : j ∉ M.N i := by rw [M.symm]; exact fun a => u (mem_inter.mpr ⟨a,s m⟩)
    rw [expand R d (S ∪ (M.N i ∩ R)) j (by simp [l]) (union_subset s inter_subset_right),
      expand R d (S ∪ (M.N j ∩ R)) i (by simp [m]) (union_subset s inter_subset_right)]
    rw [show (S ∪ (M.N i ∩ R)).erase j = S.erase j ∪ (M.N i ∩ R) by ext; grind,
      show (S ∪ (M.N j ∩ R)).erase i = S.erase i ∪ (M.N j ∩ R) by ext; grind,
      M.commute j i v,union_right_comm S (M.N i ∩ R)]
    abel
termination_by (d,S.card)
decreasing_by all_goals first | exact Prod.Lex.right _ (card_erase_lt_of_mem (by assumption))
                              | exact Prod.Lex.left _ _ (by omega)

theorem positive (R : Finset ι) (d : ℕ) (S : Finset ι) (s : S ⊆ R)
    (f : Pay Ω) (h : 0 ≤ f) : 0 ≤ series M R d S f := by
  cases hd : d with
  | zero => simp
  | succ d =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,m⟩
    · simpa
    rw [expand M R d S i m s]
    exact fun x => add_nonneg (positive R _ _ ((erase_subset _ _).trans s) _ h x)
      (positive R _ _ (union_subset s inter_subset_right) _ ((M.zero i).symm.le.trans (M.mono i h)) x)
termination_by (d,S.card)
decreasing_by
  all_goals subst_vars
  · exact Prod.Lex.right _ (card_erase_lt_of_mem m)
  · exact Prod.Lex.left _ _ (by omega)

theorem more (R : Finset ι) (d : ℕ) (S : Finset ι) (s : S ⊆ R)
    (f g : Pay Ω) (h : f ≤ g) (z : 0 ≤ g) :
    series M R d S f ≤ series M R (d+1) S g := by
  cases hd : d with
  | zero => rw [nil]; exact positive M _ _ _ s _ z
  | succ d =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,m⟩
    · simpa
    rw [expand M R d S i m s,expand M R (d+1) S i m s]
    exact fun x => add_le_add (more R _ _ ((erase_subset _ _).trans s) _ _ h z x)
      (more R _ _ (union_subset s inter_subset_right) _ _ (M.mono i h)
        ((M.zero i).symm.le.trans (M.mono i z)) x)
termination_by (d,S.card)
decreasing_by
  all_goals subst_vars
  · exact Prod.Lex.right _ (card_erase_lt_of_mem m)
  · exact Prod.Lex.left _ _ (by omega)

variable [Fintype ι]

def all (d : ℕ) (S : Finset ι) := series M univ d S
def away (b : ι) (d : ℕ) (S : Finset ι) := series M (univ \ M.N b) d (S \ M.N b)

theorem split_all (d : ℕ) {S : Finset ι} {i : ι} (m : i ∈ S) (f : Pay Ω) :
    all M (d+1) S f = all M (d+1) (S.erase i) f + all M d (S ∪ M.N i) (M.K i f) := by
  simpa [all] using expand M univ d S i m (subset_univ _) f

theorem skip (b : ι) (d : ℕ) {S : Finset ι} {i : ι} (h : i ∈ M.N b) (f : Pay Ω) :
    away M b d S f = away M b d (S.erase i) f := by
  unfold away
  rw [show S \ M.N b = S.erase i \ M.N b by ext; grind]

theorem split_away (b : ι) (d : ℕ) {S : Finset ι} {i : ι} (m : i ∈ S)
    (h : i ∉ M.N b) (f : Pay Ω) :
    away M b (d+1) S f = away M b (d+1) (S.erase i) f +
      away M b d (S ∪ M.N i) (M.K i f) := by
  unfold away
  rw [expand M _ d _ i (mem_sdiff.mpr ⟨m,h⟩) (by intro x; simp)]
  rw [show (S \ M.N b).erase i = S.erase i \ M.N b by ext; grind,
    show S \ M.N b ∪ (M.N i ∩ (univ \ M.N b)) = (S ∪ M.N i) \ M.N b by ext; grind]

/-- Prefix one resampling. Traces avoiding its closed neighborhood
can commute it all the way to the opposite end. -/
theorem prefix_bound (b : ι) (d : ℕ) (S : Finset ι) (f : Pay Ω) (p : 0 ≤ f) :
    M.K b (all M d S f) + away M b (d+1) S f ≤
      all M (d+1) S f + (if b ∈ S then 0 else away M b d S (M.K b f)) := by
  cases hd : d with
  | zero =>
    have a (R T : Finset ι) : series M R 1 T f = f := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        rw [series]
        simp only [one_ne_zero,↓reduceDIte,Nat.sub_self,nil,add_zero]
        split
        · next h => exact ih _ (erase_ssubset h.choose_spec)
        · rfl
    simp [all,away,M.zero,a]
  | succ d =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,m⟩
    · simp [all,away]; exact le_of_eq (add_comm _ _)
    by_cases u : b ∈ S
    · have e := prefix_bound b (d+1) (S.erase b) f p
      have q := prefix_bound b d (S ∪ M.N b) (M.K b f)
        ((M.zero b).symm.le.trans (M.mono b p))
      have w (n : ℕ) (g : Pay Ω) :
          away M b n (S ∪ M.N b) g = away M b n (S.erase b) g := by
        have := M.self b
        unfold away
        rw [show (S ∪ M.N b) \ M.N b = S.erase b \ M.N b by ext; grind]
      rw [split_all M d u,split_all M (d+1) u,skip M b _ (M.self b),M.add]
      simp only [mem_erase,ne_eq,not_true_eq_false,false_and,mem_union,u,true_or,
        ↓reduceIte,add_zero,w] at e q ⊢
      intro x
      specialize e x
      specialize q x
      simp only [Pi.add_apply] at *
      linarith only [e,q]
    have e := prefix_bound b (d+1) (S.erase i) f p
    have q := prefix_bound b d (S ∪ M.N i) (M.K i f)
      ((M.zero i).symm.le.trans (M.mono i p))
    rw [split_all M d m,split_all M (d+1) m,M.add]
    by_cases j : i ∈ M.N b
    · rw [skip M b _ j,skip M b (d+1) j]
      have y := (M.symm _ _).mp j
      simp only [mem_erase,u,and_false,mem_union,y,or_true,↓reduceIte,add_zero] at e q ⊢
      have r := positive M (univ \ M.N b) (d+1) ((S ∪ M.N i) \ M.N b)
        (by intro x; simp) (M.K i f) ((M.zero i).symm.le.trans (M.mono i p))
      change 0 ≤ away M b (d+1) (S ∪ M.N i) (M.K i f) at r
      intro x
      specialize e x
      specialize q x
      specialize r x
      simp only [Pi.zero_apply,Pi.add_apply] at *
      linarith only [e,q,r]
    · rw [split_away M b _ m j,split_away M b d m j,M.commute i b j]
      have y : b ∉ M.N i := fun l => j ((M.symm _ _).mp l)
      simp only [mem_erase,u,and_false,mem_union,y,or_false,↓reduceIte] at e q ⊢
      intro x
      specialize e x
      specialize q x
      simp only [Pi.add_apply] at *
      linarith only [e,q]
termination_by (d,S.card)
decreasing_by
  all_goals subst_vars
  all_goals first | exact Prod.Lex.right _ (card_erase_lt_of_mem u) | exact Prod.Lex.right _ (card_erase_lt_of_mem m) | exact Prod.Lex.left _ _ (by omega)

def factor (u : ι → ℝ) (S : Finset ι) := ∏ i ∈ S, (1+u i)
structure Witness (M : System ι Ω) (E : Pay Ω → ℝ) (u : ι → ℝ) : Prop where
  norm : E 1 = 1
  zero : E 0 = 0
  add : ∀ f g, E (f+g) = E f + E g
  mono : Monotone E
  pos : ∀ i, 0 ≤ u i
  charge : ∀ i f, 0 ≤ f → E (M.K i f) * factor u (M.N i) ≤ E f * u i

variable {E : Pay Ω → ℝ} {u : ι → ℝ}
omit [Fintype ι] in
theorem product (h : ∀ i, 0 ≤ u i) (S : Finset ι) : 1 ≤ factor u S := by
  induction S using Finset.induction_on with
  | empty => simp [factor]
  | @insert a S m ih =>
    rw [factor,prod_insert m]
    exact one_le_mul_of_one_le_of_one_le (by linarith [h a]) ih

theorem average (w : Witness M E u) (d : ℕ) (S : Finset ι) (f : Pay Ω) (p : 0 ≤ f) :
    E (all M d S f) ≤ E f * factor u S := by
  have z := w.zero.symm.le.trans (w.mono p)
  have h (s : Finset ι) := (zero_le_one.trans (product w.pos s))
  cases hd : d with
  | zero => simpa [all,w.zero] using mul_nonneg z (h S)
  | succ d =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,m⟩
    · simp [all,factor]
    have q := (M.zero i).symm.le.trans (M.mono i p)
    have a := average w (d+1) (S.erase i) f p
    have b := average w d (S ∪ M.N i) (M.K i f) q
    have r : factor u (S ∪ M.N i) ≤ factor u (S.erase i) * factor u (M.N i) := by
      have v : S.erase i ∪ M.N i = S ∪ M.N i := by
        have := M.self i
        ext; grind
      have l := le_mul_of_one_le_right (h (S.erase i ∪ M.N i))
        (product w.pos (S.erase i ∩ M.N i))
      unfold factor at *
      rw [prod_union_inter,v] at l
      exact l
    have c := mul_le_mul_of_nonneg_left r (w.zero.symm.le.trans (w.mono q))
    have l := mul_le_mul_of_nonneg_right (w.charge i f p) (h (S.erase i))
    rw [split_all M _ m,w.add,show factor u S = factor u (S.erase i)*(1+u i) from
      (Finset.prod_erase_mul S (fun j => 1+u j) m).symm]
    linarith only [a,b,c,l]
termination_by (d,S.card)
decreasing_by
  all_goals subst_vars
  · exact Prod.Lex.right _ (card_erase_lt_of_mem m)
  · exact Prod.Lex.left _ _ (by omega)

def potential (i : ι) (d : ℕ) := all M (d+1) {i} 1

theorem unit (i : ι) (d : ℕ) : 1 ≤ potential M i d := by
  rw [potential,split_all M d (mem_singleton_self i)]
  have z := positive M univ d ({i} ∪ M.N i) (subset_univ _) (M.K i 1)
    ((M.zero i).symm.le.trans (M.mono i zero_le_one))
  simp only [all,erase_singleton,empty]
  exact fun x => le_add_of_nonneg_right (z x)

theorem pay (i b : ι) (d : ℕ) :
    M.K b (potential M i d) + (if b=i then 1 else 0) ≤ potential M i (d+1) := by
  have h := prefix_bound M b (d+1) {i} 1 zero_le_one
  by_cases e : b=i
  · subst b
    have z (k : ℕ) : away M i (k+1) {i} 1 = 1 := by
      rw [skip M i _ (M.self i)]
      simp [away]
    simpa only [mem_singleton_self,↓reduceIte,add_zero,z,potential] using h
  have l : away M b (d+1) {i} (M.K b 1) ≤ away M b (d+1+1) {i} 1 :=
    more M _ _ _ (by intro x; simp) _ _ (M.sub b) zero_le_one
  simp only [mem_singleton,e,↓reduceIte] at h
  intro x
  specialize h x
  specialize l x
  simp only [potential,e,↓reduceIte,Pi.add_apply,Pi.zero_apply] at *
  linarith only [h,l]

/-- Pick any currently violated event, or stop. -/
def Legal (pick : Ω → Option ι) := ∀ s b, pick s = some b → M.K b 1 s = 1

def draws (pick : Ω → Option ι) (i : ι) : ℕ → Pay Ω
  | 0 => 0
  | d+1 => fun s => match pick s with
    | none => 0
    | some b => (if b=i then 1 else 0) + M.K b (draws pick i d) s

variable {pick : Ω → Option ι}

theorem bounded (a : Legal M pick) (i : ι) (d : ℕ) :
    draws M pick i d + 1 ≤ potential M i d := by
  induction d with
  | zero => simpa [draws] using unit M i 0
  | succ d ih =>
    intro s
    rw [Pi.add_apply,draws]
    cases e : pick s with
    | none => simpa [e] using unit M i (d+1) s
    | some b =>
      have h := M.mono b ih s
      rw [M.add,Pi.add_apply,a _ _ e] at h
      have z := pay M i b d s
      by_cases p : b=i <;> simp [p,e] at * <;> linarith only [z,h]

theorem expected (w : Witness M E u) (a : Legal M pick) (i : ι) (d : ℕ) :
    E (draws M pick i d) ≤ u i := by
  have h := (w.mono (bounded M a i d)).trans (average M w (d+1) {i} 1 zero_le_one)
  rw [w.add,w.norm] at h
  simp [factor] at h; linarith

theorem total (w : Witness M E u) (a : Legal M pick) (d : ℕ) :
    (∑ i, E (draws M pick i d)) ≤ ∑ i, u i :=
  sum_le_sum fun i _ => expected M w a i d

/-- The extended running count is the supremum over truncated expectations. -/
theorem unlimited (w : Witness M E u) (a : Legal M pick) :
    sSup (Set.range (fun d => ∑ i, E (draws M pick i d))) ≤ ∑ i, u i := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  exact total M w a d

section Variables
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
structure Instance (ι V X : Type) [Fintype X] where
  prob : V → X → ℝ
  pos : ∀ v x, 0 ≤ prob v x
  norm : ∀ v, ∑ x, prob v x = 1
  scope : ι → Finset V
  bad : ι → (V → X) → Bool
  depends : ∀ i s t, (∀ v ∈ scope i, s v = t v) → bad i s = bad i t

variable (P : Instance ι V X)
def density (s : V → X) := ∏ v, P.prob v (s v)
def mean (f : Pay (V → X)) := ∑ s, density P s * f s
def swapIn (i : ι) (s t : V → X) := fun v => if v ∈ P.scope i then t v else s v
def K (i : ι) (f : Pay (V → X)) (s : V → X) :=
  if P.bad i s then mean P (fun t => f (swapIn P i s t)) else 0
def near (i : ι) := insert i (univ.filter fun j => ¬ Disjoint (P.scope i) (P.scope j))
def chance (i : ι) := mean P (fun s => if P.bad i s then 1 else 0)

omit [DecidableEq ι] [Fintype ι] [DecidableEq V] in
theorem positiveD (s : V → X) : 0 ≤ density P s := prod_nonneg fun _ _ => P.pos _ _

omit [DecidableEq ι] [Fintype ι] in
theorem normalized : ∑ s, density P s = 1 := by
  unfold density
  rw [← Fintype.prod_sum (κ:=fun _ => X) P.prob]
  simp [P.norm]

omit [DecidableEq ι] [Fintype ι] in
theorem allowed (i : ι) (s : V → X) :
    K P i 1 s = if P.bad i s then 1 else 0 := by
  simp [K,mean,normalized]

omit [DecidableEq ι] [Fintype ι] in
theorem independent (i j : ι) (l : Disjoint (P.scope i) (P.scope j)) (f : Pay (V → X)) :
    K P i (K P j f) = K P j (K P i f) := by
  funext s
  have a (x y) (d : Disjoint (P.scope x) (P.scope y)) (t : V → X) :
      P.bad x (swapIn P y s t) = P.bad x s := by
    apply P.depends
    intro v h
    simp [swapIn,Finset.disjoint_left.mp d h]
  have r (t u : V → X) : swapIn P j (swapIn P i s t) u = swapIn P i (swapIn P j s u) t := by
    funext v
    by_cases h : v ∈ P.scope i
    · simp [swapIn,h,Finset.disjoint_left.mp l h]
    simp [swapIn,h]
  cases b : P.bad i s <;> cases c : P.bad j s <;>
    simp [K,a i j l,a j i l.symm,b,c,mean,mul_sum,r]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

def process : System ι (V → X) where
  N := near P
  self i := by simp [near]
  symm i j := by simp [near,eq_comm,disjoint_comm]
  K := K P
  zero i := by ext; simp [K,mean]
  add i f g := by funext s; cases b : P.bad i s <;> simp [K,b,mean,mul_add,sum_add_distrib]
  mono i := by
    intro f g h s
    unfold K
    split
    · exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h _) (positiveD P j))
    exact le_rfl
  sub i s := by rw [allowed]; simp; split <;> simp
  commute i j m := by
    simp [near] at m
    exact independent P i j m.2.symm

def exchange (i : ι) : ((V → X) × (V → X)) ≃ ((V → X) × (V → X)) where
  toFun z := (swapIn P i z.2 z.1,swapIn P i z.1 z.2)
  invFun z := (swapIn P i z.2 z.1,swapIn P i z.1 z.2)
  left_inv z := by ext v <;> simp [swapIn] <;> split <;> rfl
  right_inv z := by ext v <;> simp [swapIn] <;> split <;> rfl

omit [DecidableEq ι] [Fintype ι] in
theorem resampling (i : ι) (f : Pay (V → X)) :
    mean P (K P i f) = chance P i * mean P f := by
  let a (z : (V → X) × (V → X)) :=
    if P.bad i z.1 then density P z.1 * (density P z.2 * f (swapIn P i z.1 z.2)) else 0
  let b (z : (V → X) × (V → X)) :=
    (density P z.1 * (if P.bad i z.1 then (1:ℝ) else 0)) * (density P z.2 * f z.2)
  have h : ∑ z, a z = ∑ z, b z := by
    apply Fintype.sum_equiv (exchange P i)
    rintro ⟨s,t⟩
    have e : P.bad i (swapIn P i t s) = P.bad i s := P.depends _ _ _ (by
      intro v m; simp [swapIn,m])
    have d : density P (swapIn P i t s) * density P (swapIn P i s t) = density P s * density P t := by
      unfold density
      rw [←prod_mul_distrib,←prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      unfold swapIn
      split <;> ring
    simp only [a,b,exchange,Equiv.coe_fn_mk,e]
    split
    · simp only [mul_one,←mul_assoc,d]
    · simp
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  unfold chance mean
  rw [sum_mul]
  simpa only [a,b,K,mean,mul_sum,ite_mul,mul_ite,mul_zero,
    zero_mul,sum_ite_irrel,sum_const_zero] using h

theorem local_lemma (q : ∀ i, 0 ≤ u i)
    (h : ∀ i, chance P i * factor u (near P i) ≤ u i) :
    Witness (process P) (mean P) u where
  norm := by simp [mean,normalized]
  zero := by simp [mean]
  add f g := by simp [mean,mul_add,sum_add_distrib]
  mono := fun _ _ m => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (m i) (positiveD P i)
  pos := q
  charge i f l := by
    have p : 0 ≤ mean P f := sum_nonneg (fun j _ => mul_nonneg (positiveD P j) (l j))
    change mean P (K P i f) * factor u (near P i) ≤ _
    rw [resampling,mul_comm (chance P i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) p

theorem moser_tardos (q : ∀ i, 0 ≤ u i)
    (h : ∀ i, chance P i * factor u (near P i) ≤ u i)
    (choose : (V → X) → Option ι) (ok : ∀ s i, choose s = some i → P.bad i s) :
    (∀ i d, mean P (draws (process P) choose i d) ≤ u i) ∧
    sSup (Set.range (fun d => ∑ i, mean P (draws (process P) choose i d))) ≤ ∑ i, u i := by
  have p : Legal (process P) choose := by
    intro s i e
    change K P i 1 s = 1
    rw [allowed,ite_eq_left (ok _ _ e)]
  have w := local_lemma P q h
  exact ⟨expected _ w p,unlimited _ w p⟩
end Variables
end AlgorithmAnalysis.Resample
