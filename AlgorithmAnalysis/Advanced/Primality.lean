module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! One-sided correctness and counting for the classical strong
probable-prime test. Each round draws from all nonzero residues. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Primality
open Finset
open scoped Classical
variable {n p q r d s i j : ℕ}

def level (d : ℕ) (x : ZMod n) : ℕ → Prop
  | 0 => x^d = 1
  | i+1 => x^(d*2^i) = -1
def pass (d s : ℕ) (x : ZMod n) := ∃ i ≤ s, level d x i
def bucket (n d i : ℕ) [NeZero n] := univ.filter fun x : ZMod n => level d x i
def yes (n d s : ℕ) [NeZero n] := univ.filter fun x : ZMod n => pass d s x

theorem signs (h : 2 < n) : (1 : ZMod n) ≠ -1 := by
  intro e
  have w : ((2 : ℕ) : ZMod n)=0 := by simpa only [Nat.cast_ofNat,one_add_one_eq_two] using (eq_neg_iff_add_eq_zero.mp e)
  exact h.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp w))

theorem after {x : ZMod n} (a : level d x i) (h : i ≤ s) : x^(d*2^s)=1 := by
  induction s, h using Nat.le_induction with
  | base =>
    cases i with
    | zero => simpa [level] using a
    | succ i =>
      rw [pow_succ,← mul_assoc,pow_mul,show x^(d*2^i) = -1 from a]
      simp
  | succ k _ ih => rw [pow_succ,← mul_assoc,pow_mul,ih,one_pow]

theorem distinct (h : 2 < n) {x : ZMod n} (a : level d x i) (b : level d x j)
    (e : i < j) : False := by
  cases j with
  | zero => omega
  | succ j => exact signs h ((after a (s:=j) (by omega)).symm.trans b)

theorem disjoint_levels [NeZero n] (h : 2 < n) (d s : ℕ) :
    ∑ i ∈ range (s+1), (bucket n d i).card = (yes n d s).card := by
  have w : yes n d s = (range (s+1)).biUnion (fun i => bucket n d i) := by
    ext x
    rw [yes,mem_filter]
    simp only [bucket,mem_filter,mem_univ,true_and,pass,mem_biUnion,mem_range,Nat.lt_succ_iff]
  rw [w,card_biUnion]
  intro i _ j _ a
  apply disjoint_left.mpr
  intro x b c
  have u := (mem_filter.mp b).2
  have v := (mem_filter.mp c).2
  exact (lt_or_gt_of_ne a).elim (distinct h u v) (distinct h v u)

theorem sound {x : ZMod n} (w : pass d s x) : x^(d*2^s)=1 := by
  obtain ⟨i,e,b⟩ := w
  exact after b e

theorem prime_round [Fact n.Prime] {x : ZMod n} (e : x ≠ 0) (h : n-1=d*2^s) :
    pass d s x := by
  have z := ZMod.pow_card_sub_one_eq_one e
  rw [h] at z
  clear h
  induction s with
  | zero => exact ⟨0,le_rfl,by simpa [level] using z⟩
  | succ s ih =>
    rw [pow_succ,← mul_assoc,pow_mul] at z
    rcases sq_eq_one_iff.mp z with y|y
    · obtain ⟨k,a,b⟩ := ih y
      exact ⟨k,by omega,b⟩
    exact ⟨s+1,le_rfl,y⟩

theorem translate [NeZero n] (S : Finset (ZMod n)) (u : ZMod n) (v : IsUnit u)
    (free : ∀ x ∈ S, u*x ∉ S) : 2*S.card ≤ n := by
  let T := S.image (u*·)
  have e : Disjoint S T := disjoint_left.mpr (by
    intro x a b
    obtain ⟨y,h,rfl⟩ := mem_image.mp b
    exact free _ h a)
  have h := card_le_univ (S ∪ T)
  have g : T.card=S.card := card_image_of_injective _ (fun _ _ => v.mul_left_cancel)
  rw [card_union_of_disjoint e,g,ZMod.card] at h
  omega

theorem half [NeZero n] (h : 2<n) (o : Odd d) (i : ℕ) :
    2*(bucket n d i).card ≤ n := by
  cases i with
  | zero =>
    apply translate _ (-1) isUnit_one.neg
    intro x a b
    have r : x^d=1 := (mem_filter.mp a).2
    have t : (-1*x)^d=1 := (mem_filter.mp b).2
    rw [mul_pow,o.neg_one_pow,r,mul_one] at t
    exact signs h t.symm
  | succ i =>
    by_cases u : (bucket n d (i+1)).Nonempty
    · obtain ⟨y,w⟩ := u
      have a : y^(d*2^i) = -1 := (mem_filter.mp w).2
      have b : y^(d*2^(i+1))=1 := after (i:=i+1) a le_rfl
      apply translate _ y (IsUnit.of_pow_eq_one b (by have := o.pos; positivity))
      intro x l t
      have r : x^(d*2^i)= -1 := (mem_filter.mp l).2
      have q : (y*x)^(d*2^i) = -1 := (mem_filter.mp t).2
      rw [mul_pow,a,r,neg_one_mul,neg_neg] at q
      exact signs h q
    simp [not_nonempty_iff_eq_empty.mp u]


theorem crt [NeZero p] [NeZero q] (c : p.Coprime q) (d i : ℕ) :
    (bucket (p*q) d i).card ≤ (bucket p d i).card * (bucket q d i).card := by
  let f := ZMod.chineseRemainder c
  rw [← card_product]
  apply card_le_card_of_injOn f _ f.injective.injOn
  intro x h
  have v := (mem_filter.mp h).2
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · cases i with
    | zero => simpa [level] using congrArg Prod.fst (congrArg f (show x^d=1 from v))
    | succ i => simpa [level] using congrArg Prod.fst (congrArg f (show x^(d*2^i)= -1 from v))
  cases i with
  | zero => simpa [level] using congrArg Prod.snd (congrArg f (show x^d=1 from v))
  | succ i => simpa [level] using congrArg Prod.snd (congrArg f (show x^(d*2^i)= -1 from v))

theorem split_bound [NeZero p] [NeZero q] (c : p.Coprime q) (hp : 2 < p) (hq : 2 < q)
    (o : Odd d) (s : ℕ) :
    2*(yes (p*q) d s).card ≤ p*(yes q d s).card := by
  rw [← disjoint_levels (n:=p*q) (by nlinarith),← disjoint_levels hq,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  exact (Nat.mul_le_mul_left 2 (crt c d i)).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (half hp o i))

theorem three [NeZero p] [NeZero q] [NeZero r] (c : p.Coprime (q*r)) (b : q.Coprime r)
    (hp : 2 < p) (hq : 2 < q) (hr : 2 < r) (o : Odd d) (s : ℕ) :
    4*(yes (p*(q*r)) d s).card ≤ p*(q*r) := by
  have t : (yes r d s).card ≤ r := by simpa [ZMod.card] using card_le_univ (yes r d s)
  have a := split_bound c hp (by nlinarith) o s
  have e := (split_bound b hq hr o s).trans (Nat.mul_le_mul_left q t)
  nlinarith [Nat.mul_le_mul_left p e]

theorem two [Fact q.Prime] [NeZero p] (c : p.Coprime q)
    (hp : 2 < p) (lt : p < q) (o : Odd d) (h : p*q-1=d*2^s) :
    4*(yes (p*q) d s).card ≤ p*q := by
  obtain ⟨u,U⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at U
  have y : (u : ZMod q)^(d*2^s) ≠ 1 := by
    intro v
    have e : u^(d*2^s)=1 := Units.ext (by simpa using v)
    have g : q-1 ∣ d*2^s := by rw [← U]; exact orderOf_dvd_of_pow_eq_one e
    have a : d*2^s = p*(q-1)+(p-1) := by
      rw [← h]
      have z : q= q-1+1 := by omega
      have k := congrArg (p*·) z
      rw [mul_add,mul_one] at k
      omega
    rw [a,Nat.dvd_add_right (dvd_mul_left _ _)] at g
    exact (show p-1<q-1 by omega).not_ge (Nat.le_of_dvd (by omega) g)
  have t : 2*(yes q d s).card ≤ q := by
    apply translate _ u u.isUnit
    intro x a b
    have z := sound (mem_filter.mp b).2
    rw [mul_pow,sound (mem_filter.mp a).2,mul_one] at z
    exact y z
  nlinarith [split_bound c hp (hp.trans lt) o s,Nat.mul_le_mul_left p t]


theorem phi (h : p.Prime) (r : ℕ) : (p*r).totient ≤ (p-1)*r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases z : r=0
    · simp [z]
    by_cases w : p ∣ r
    · rw [Nat.totient_mul_of_dvd w]
      obtain ⟨k,rfl⟩ := w
      have a : k < p*k := by
        have e : k ≠ 0 := by intro e; simp [e] at z
        nlinarith [h.two_le, Nat.pos_of_ne_zero e]
      exact (Nat.mul_le_mul_left p (ih k a)).trans_eq (by ring)
    rw [Nat.totient_mul_of_prime_of_not_dvd h w]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)

theorem nilpotent {x : ZMod n} (e : x*x=0) (k : ℕ) :
    (1+x)^k=1+(k:ZMod n)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih]
    push_cast
    linear_combination (k:ZMod n)*e

theorem repeated [NeZero p] [NeZero r] (a : p.Prime) (b : 2 < p) (t : p ∣ r)
    (h : p*r-1=d*2^s) :
    4*(yes (p*r) d s).card ≤ p*r := by
  let Y := yes (p*r) d s
  let w (i : ℕ) := 1 + ((i*r : ℕ) : ZMod (p*r))
  have r0 : 0<r := Nat.pos_of_ne_zero (NeZero.ne _)
  have h0 : 1 < p*r := by nlinarith
  have nil (i : ℕ) : w i ^ (p*r) = 1 := by
    have u : ((i*r : ℕ) : ZMod (p*r))*↑(i*r) = 0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
      exact Nat.mul_dvd_mul (t.trans (dvd_mul_left _ _)) (dvd_mul_left _ _)
    unfold w
    rw [nilpotent u,CharP.cast_eq_zero _ (p*r),zero_mul,add_zero]
  have g (x : ZMod (p*r)) (e : x∈Y) : x^(p*r-1) = 1 := by
    rw [h]; exact sound (mem_filter.mp e).2
  have v (x : ZMod (p*r)) (e : x∈Y) : x^(p*r) = x := by
    have l := pow_succ x (p*r-1)
    rw [Nat.sub_add_cancel h0.le,g _ e,one_mul] at l
    exact l
  have xu (x : ZMod (p*r)) (e : x∈Y) : IsUnit x :=
    IsUnit.of_pow_eq_one (g _ e) (by omega)
  let F : Fin p × ↥Y → (ZMod (p*r))ˣ := fun z =>
    ((IsUnit.of_pow_eq_one (nil z.1.val) (by omega)).mul (xu _ z.2.property)).unit
  have inj : Function.Injective F := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have f : w i.val*x.val = w j.val*y.val := congrArg Units.val e
    have m := congrArg (· ^ (p*r)) f
    change (w i.val*x.val)^(p*r) = (w j.val*y.val)^(p*r) at m
    rw [mul_pow,mul_pow,nil,nil,v _ x.property,v _ y.property,one_mul,one_mul] at m
    obtain rfl := Subtype.ext m
    have l := (xu _ x.property).mul_right_cancel f
    unfold w at l
    have k := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_left_cancel l)
    have d := k.eq_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right i.isLt r0)
      (Nat.mul_lt_mul_of_pos_right j.isLt r0)
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right r0 d)) rfl
  have z := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,ZMod.card_units_eq_totient] at z
  have k : p*(4*Y.card) ≤ p*(p*r) := by
    have l : 4*(p-1) ≤ p*p := by nlinarith [Nat.sub_add_cancel (show 1≤p by omega)]
    nlinarith [z.trans (phi a r),Nat.mul_le_mul_right r l]
  exact Nat.le_of_mul_le_mul_left k (by omega)


theorem composite [NeZero n] (a : 2<n) (b : Odd n) (z : ¬n.Prime)
    (o : Odd d) (h : n-1=d*2^s) :
    4*(yes n d s).card ≤ n := by
  have large (p : ℕ) (u : p ∣ n) (v : 1<p) : 2<p := by
    have := Nat.odd_iff.mp (b.of_dvd_nat u)
    omega
  by_cases g : Squarefree n
  · obtain ⟨p,P,r,rfl⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
    have hp := large p (dvd_mul_right ..) P.one_lt
    have hr : 1<r := by
      by_contra! v
      rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
      · simp at a
      exact z (by simpa)
    have u := large r (dvd_mul_left ..) hr
    have : NeZero p := ⟨by omega⟩
    have : NeZero r := ⟨by omega⟩
    have c := Nat.coprime_of_squarefree_mul g
    by_cases R : r.Prime
    · rcases lt_trichotomy p r with l|l|l
      · have : Fact r.Prime := ⟨R⟩
        exact two c hp l o h
      · exact ((P.coprime_iff_not_dvd.mp c) (l ▸ dvd_refl _)).elim
      have : Fact p.Prime := ⟨P⟩
      have v : r*p-1=d*2^s := by rwa [mul_comm]
      have w := two c.symm u l o v
      have move (x y : ℕ) [NeZero x] [NeZero y] (e : x=y)
          (t : 4*(yes x d s).card ≤ x) : 4*(yes y d s).card ≤ y := by subst y; exact t
      exact move _ _ (mul_comm r p) w
    obtain ⟨q,Q,k,rfl⟩ := Nat.exists_prime_and_dvd (n:=r) (by omega)
    have K : 1<k := by
      by_contra! v
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
      · simp at hr
      exact R (by simpa)
    have : NeZero q := ⟨Q.ne_zero⟩
    have : NeZero k := ⟨by omega⟩
    exact three c (Nat.coprime_of_squarefree_mul g.of_mul_right) hp
      (large q ((dvd_mul_right ..).trans (dvd_mul_left ..)) Q.one_lt)
      (large k ((dvd_mul_left ..).trans (dvd_mul_left ..)) K) o s
  rw [Nat.squarefree_iff_prime_squarefree] at g
  push Not at g
  obtain ⟨p,P,r,e⟩ := g
  rw [mul_assoc] at e
  subst n
  have hp := large p (dvd_mul_right ..) P.one_lt
  have : NeZero p := ⟨P.ne_zero⟩
  have : NeZero (p*r) := ⟨fun v => by rw [v,mul_zero] at a; omega⟩
  exact repeated P hp (dvd_mul_right ..) h

theorem quarter [NeZero n] (a : 2<n) (b : Odd n) (z : ¬n.Prime)
    (o : Odd d) (h : n-1=d*2^s) :
    4*(yes n d s).card ≤ n-1 := by
  have := composite a b z o h
  have := Nat.odd_iff.mp b
  omega

def probability (n d s r : ℕ) [NeZero n] : ℚ :=
  ((yes n d s).card : ℚ)^r / ((n-1:ℕ) : ℚ)^r

theorem independent [NeZero n] (a : 2<n) (b : Odd n) (z : ¬n.Prime)
    (o : Odd d) (h : n-1=d*2^s) (r : ℕ) :
    probability n d s r ≤ (1/4:ℚ)^r := by
  have u : (0:ℚ) < ((n-1:ℕ):ℚ) := by exact_mod_cast (show 0<n-1 by omega)
  rw [probability,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ u (by norm_num),one_mul,mul_comm]
  exact_mod_cast quarter a b z o h


/-- Binary powering starts with the leading one. -/
def power (x : ZMod n) (d : ℕ) : ZMod n × ℕ :=
  if h : d < 2 then (x,0)
  else
    let z := power x (d/2)
    if d%2=0 then (z.1*z.1,z.2+1) else (z.1*z.1*x,z.2+2)
termination_by d
decreasing_by omega

theorem powering {d : ℕ} (x : ZMod n) (pd : 0 < d) :
    (power x d).1 = x^d ∧ (power x d).2 ≤ 2*Nat.log 2 d := by
  rw [power]
  split
  next h => simp [show d=1 by omega]
  next h =>
    obtain ⟨a,b⟩ := powering x (d:=d/2) (by omega)
    rw [Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ d by omega)]
    split
    next e =>
      simp only [a,← pow_add]
      exact ⟨congrArg (x^·) (by omega),by omega⟩
    next e =>
      simp only [a,← pow_add,← pow_succ]
      exact ⟨congrArg (x^·) (by omega),by omega⟩
termination_by d
decreasing_by omega

def squares (x : ZMod n) : ℕ → List (ZMod n)
  | 0 => []
  | 1 => [x]
  | k+2 => x :: squares (x*x) (k+1)

theorem sequence (x y : ZMod n) (s : ℕ) :
    y ∈ squares x s ↔ ∃ i < s, x^(2^i)=y := by
  induction s generalizing x with
  | zero => simp [squares]
  | succ s ih =>
    have e : squares x (s+1) = x :: squares (x*x) s := by cases s <;> rfl
    rw [e,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,h,a⟩)
      · exact ⟨0,by omega,by simp⟩
      exact ⟨i+1,by omega,by rw [pow_succ',pow_mul,sq]; exact a⟩
    rintro ⟨i,h,a⟩
    cases i with
    | zero => exact .inl (by simpa using a.symm)
    | succ i =>
      rw [pow_succ',pow_mul,sq] at a
      exact .inr ⟨_,by omega,a⟩

def round (x : ZMod n) (d s : ℕ) :=
  let y := (power x d).1
  y=1 ∨ -1 ∈ squares y s

theorem implements (x : ZMod n) (pd : 0<d) : round x d s ↔ pass d s x := by
  simp only [round,(powering x pd).1,sequence]
  constructor
  · rintro (a|⟨i,h,v⟩)
    · exact ⟨0,by omega,a⟩
    exact ⟨i+1,h,by rw [level,pow_mul]; exact v⟩
  rintro ⟨i,h,a⟩
  cases i with
  | zero => exact .inl a
  | succ i =>
    rw [level,pow_mul] at a
    exact .inr ⟨i,h,a⟩

def products (x : ZMod n) (d s : ℕ) := (power x d).2 + (s-1)

theorem arithmetic (x : ZMod n) (pd : 0<d) (h : n-1=d*2^s) (r : ℕ) :
    r * products x d s ≤ r * (2*Nat.log 2 n) := by
  have v := Nat.pow_log_le_self (b:=2) pd.ne'
  have e : Nat.log 2 d + s ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ v).trans (h ▸ Nat.sub_le _ _)
  apply Nat.mul_le_mul_left
  unfold products
  have := (powering x pd).2
  omega

/-- A bit pass touches a single bit position. Allow three passes
over b+1 positions per reduced addition and two additions per bit
of a multiplier, plus b positions for each equality test. -/
def bits (b count tests : ℕ) := count*(2*b*(3*(b+1))) + tests*b

theorem bit_budget (x : ZMod n) (pd : 0<d) (h : n-1=d*2^s) (r : ℕ) :
    let b := Nat.log 2 n+1
    r*bits b (products x d s) (s+1) ≤ r*(13*(b+1)^3) := by
  dsimp only
  apply Nat.mul_le_mul_left
  have a := arithmetic x pd h 1
  simp only [one_mul] at a
  have u : s ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    (le_trans (Nat.le_mul_of_pos_left _ pd) (h ▸ Nat.sub_le _ _))
  unfold bits
  calc
    _ ≤ 2*Nat.log 2 n * (2*(Nat.log 2 n+1)*(3*(Nat.log 2 n+1+1))) +
        (Nat.log 2 n+1)*(Nat.log 2 n+1) := by gcongr
    _ ≤ _ := by
      generalize Nat.log 2 n = k
      nlinarith [Nat.zero_le (k^2)]

end AlgorithmAnalysis.Primality
