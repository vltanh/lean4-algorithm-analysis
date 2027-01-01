module
public import AlgorithmAnalysis.Advanced.QuickTail
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.Positivity

/-! Uniform-pivot selection. Two pivots on the same side smooth the
cost lattice. Grid refinement then makes the normalized tails Cauchy. -/
@[expose] public section
namespace AlgorithmAnalysis.QuickLimit
open Finset QuickTail

abbrev Stat := ℕ → ℚ
def Q (b l r : ℕ) (f : Stat) := law b (l+r+1) l f
def shift (f : Stat) (i : ℕ) : Stat := fun c => f (i+c)

theorem splitQ (b l r : ℕ) (f : Stat) :
    (↑(l+r+1:ℕ):ℚ)* Q (b+1) l r f =
      f (l+r) + (∑ i ∈ range l, Q b i r (shift f (l+r))) +
                (∑ j ∈ range r, Q b l j (shift f (l+r))) := by
  unfold Q
  rw [law,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  rw [show l+r+1=l+(r+1) by omega,sum_range_add, sum_range_succ']
  rw [← sum_range_reflect]
  simp only [← Nat.add_assoc]
  have t : law b 0 0 (shift f (l+r)) = f (l+r) := by cases b <;> simp [law,shift]
  have p (i : ℕ) (hi : i ∈ range l) : child (l+r) l (l-1-i) = (i+r+1,i) := by
    have := mem_range.mp hi
    simp only [child,ite_eq_left (show l-1-i < l by omega),Prod.mk.injEq]
    omega
  have d (j : ℕ) : child (l+r) l (l+j+1) = (l+j+1,l) := by
    unfold child
    split_ifs <;> first | rfl | omega
  simp only [Nat.add_zero,show child (l+r) l l = (0,0) by simp [child],d]
  change _ + (_ + law b 0 0 (shift f (l+r))) = _
  rw [t]
  rw [add_comm _ (f _), ← add_assoc, add_comm _ (f _)]
  apply congrArg (· + _)
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i hi => ?_
  rw [p i hi]
  rfl

theorem swap (b l r : ℕ) (f : Stat) : Q b l r f = Q b r l f := by
  induction b generalizing l r f with
  | zero => rfl
  | succ b ih =>
    apply mul_left_cancel₀ (show (↑(l+r+1:ℕ):ℚ) ≠ 0 by positivity)
    rw [splitQ, Nat.add_comm l r, splitQ]
    have e : ∀ i, Q b i r (shift f (r+l)) = Q b r i (shift f (r+l)) := fun i => ih i r _
    have d : ∀ i, Q b l i (shift f (r+l)) = Q b i l (shift f (r+l)) := fun i => ih l i _
    simp_rw [e,d]
    ring

def unit (f : Stat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

theorem monotone (b n k : ℕ) (f g : Stat) (h : ∀ i, f i ≤ g i) :
    law b n k f ≤ law b n k g := by
  induction b generalizing n k f g with
  | zero => exact h 0
  | succ b ih =>
    cases n with
    | zero => exact h 0
    | succ n =>
      rw [law,law]
      exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => ih _ _ _ _ fun _ => h _) (by positivity)

theorem const (b n k : ℕ) (x : ℚ) : law b n k (fun _ => x) = x := by
  induction b generalizing n k with
  | zero => rfl
  | succ b ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [law,ih,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
      field_simp

theorem bounds (b l r : ℕ) {f : Stat} (u : unit f) :
    0 ≤ Q b l r f ∧ Q b l r f ≤ 1 :=
  ⟨floor_law _ _ _ _ _ (fun i => (u i).1),
    (monotone _ _ _ _ (fun _ => (1:ℚ)) (fun i => (u i).2)).trans_eq (const _ _ _ _)⟩

theorem linear (b n k : ℕ) (a c : ℚ) (f g : Stat) :
    law b n k (fun i => a*f i + c*g i) = a*law b n k f + c*law b n k g := by
  induction b generalizing n k f g with
  | zero => rfl
  | succ b ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [law,law,law]
      have t := fun u v => ih u v (fun i => f (n+i)) (fun i => g (n+i))
      simp only [t,sum_add_distrib,← mul_sum]
      ring

theorem sums (b n k m : ℕ) (h : ℕ → Stat) :
    ∑ i ∈ range m, law b n k (h i) = law b n k (fun x => ∑ i ∈ range m, h i x) := by
  induction m with
  | zero => simp [const]
  | succ m ih =>
    simp only [sum_range_succ,ih]
    simpa only [one_mul] using
      (linear b n k 1 1 (fun x => ∑ i ∈ range m, h i x) (h m)).symm

def Band (w : ℕ) (f : Stat) :=
  unit f ∧ ∀ t a, (∑ i ∈ range t, f (i+a)) ≤ w

theorem slide {w : ℕ} {f : Stat} (h : Band w f) (a : ℕ) : Band w (shift f a) := by
  refine ⟨fun i => h.1 _, fun t c => ?_⟩
  simpa only [shift,add_left_comm a] using h.2 t (a+c)

def Smooth (a : ℚ) (K : ℕ) := ∀ b l r w f, Band w f → 0 < w →
  K*w ≤ l+r+1 → l+r+1 ≤ b → Q b l r f ≤ a

theorem many (b m r w : ℕ) (f : Stat) (h : Band w f) (p : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range p, Q b j r (shift f (i+r))) ≤ p*(w:ℚ) := by
  rw [sum_comm,show (p:ℚ)*w = ∑ _j ∈ range p, (w:ℚ) by simp]
  apply sum_le_sum
  intro j _
  unfold Q
  rw [sums]
  refine (monotone _ _ _ _ (fun _ => (w:ℚ)) ?_).trans_eq (const _ _ _ _)
  intro c
  simpa only [shift,add_assoc] using h.2 m (r+c)


def pre (k : ℕ) (a : ℚ) (i : ℕ) := if i < k then a else 0

theorem initial (k m : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    (∑ i ∈ range m, pre k a i) ≤ k*a := by
  simp only [pre,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (show ((range m).filter (· < k)).card ≤ k from
      (card_le_card (show (range m).filter (· < k) ⊆ range k from
        fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range k))) ha

theorem rough {a : ℚ} {K w : ℕ} (ha : 0 ≤ a) (ih : Smooth a K)
    (b m r s : ℕ) (f : Stat) (h : Band w f) (hw : 0 < w) (hb : s+m+r ≤ b) :
    (∑ j ∈ range m, Q b (s+j) r f) ≤ m*a + ↑(K*w) := by
  have t (j) (hj : j ∈ range m) : Q b (s+j) r f ≤ a + pre (K*w) 1 j := by
    have := mem_range.mp hj
    unfold pre
    split
    · exact (bounds b _ _ h.1).2.trans (by linarith)
    · simpa using ih b (s+j) r w f h hw (by omega) (by omega)
  apply (sum_le_sum t).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simpa using add_le_add_right (initial (K*w) m 1 (by norm_num)) ((m:ℚ)*a)

theorem rectify (s p a u c : ℚ) (hp : 0 < p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (lo : p ≤ s) (hi : s ≤ 16*p) (q : s*u ≤ c+(s-p)*a) :
    u ≤ 15*a/16 + c/p := by
  have t := mul_le_mul_of_nonneg_right hi ha
  have v : (s-p)*a ≤ s*(15*a/16) := by linarith
  have y : c ≤ s*(c/p) := by
    calc
      c = p*(c/p) := (mul_div_cancel₀ c hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right lo (div_nonneg hc hp.le)
  apply le_of_mul_le_mul_left _ (hp.trans_le lo)
  rw [mul_add]
  linarith

theorem good {a : ℚ} {K w : ℕ} (ha : 0 ≤ a) (ih : Smooth a K)
    (b i r p : ℕ) (f : Stat) (h : Band w f) (hw : 0 < w)
    (hb : i+r ≤ b) (hp : 0 < p) (hi : i+r+1 ≤ 16*p) (lo : p ≤ i) :
    Q (b+1) i r f ≤ 15*a/16 +
      ((∑ j ∈ range p, Q b j r (shift f (i+r))) + (1+2*↑(K*w)))/p := by
  have z := slide h (i+r)
  have u := rough ha ih b (i-p) r p _ z hw (by omega)
  have v := rough ha ih b r i 0 _ z hw (by omega)
  simp only [zero_add] at v
  have e : (∑ j ∈ range r, Q b i j (shift f (i+r))) =
      ∑ j ∈ range r, Q b j i (shift f (i+r)) := sum_congr rfl fun j _ => swap _ _ _ _
  refine rectify (↑(i+r+1:ℕ)) _ _ _ _ (by positivity) ha ?_
    (by exact_mod_cast (show p ≤ i+r+1 by omega)) (by exact_mod_cast hi) ?_
  · exact add_nonneg (sum_nonneg fun j _ => (bounds b j r z.1).1) (by positivity)
  rw [splitQ,e]
  have d : (∑ j ∈ range i, Q b j r (shift f (i+r))) =
      (∑ j ∈ range p, Q b j r (shift f (i+r))) +
       ∑ j ∈ range (i-p), Q b (p+j) r (shift f (i+r)) := by
    simpa only [Nat.add_sub_of_le lo] using
      sum_range_add (fun j => Q b j r (shift f (i+r))) p (i-p)
  rw [d]
  rw [Nat.cast_sub lo] at u
  simp only [Nat.cast_add,Nat.cast_one]
  linarith [(h.1 (i+r)).2]


theorem side {a : ℚ} {K w : ℕ} (ha : 0 ≤ a) (ih : Smooth a K)
    (b m r p : ℕ) (f : Stat) (h : Band w f) (hw : 0 < w)
    (hb : m+r ≤ b+1) (hp : 0 < p) (hi : m+r ≤ 16*p) :
    (∑ i ∈ range m, Q (b+1) i r f) ≤
      m*(15*a/16) + (p*(a/16) + ↑(K*w)) + (w+16*(1+2*↑(K*w))) := by
  let M := fun i => ∑ j ∈ range p, Q b j r (shift f (i+r))
  let E : ℚ := 1+2*↑(K*w)
  have e : 0 ≤ E := by unfold E; positivity
  have t (i) (h' : i ∈ range m) : Q (b+1) i r f ≤
      15*a/16 + (pre p (a/16) i + pre (K*w) 1 i) + (M i+E)/p := by
    have u := mem_range.mp h'
    have nn : 0 ≤ (M i+E)/p := div_nonneg
      (add_nonneg (sum_nonneg fun j _ => (bounds b j r (slide h (i+r)).1).1) e) (by positivity)
    by_cases z : p ≤ i
    · have tt := good ha ih b i r p f h hw (by omega) hp (by omega) z
      change Q _ _ _ _ ≤ _ + (M i+E)/p at tt
      unfold pre
      split_ifs <;> linarith
    rw [pre,ite_eq_left (by omega),pre]
    split
    · linarith [(bounds (b+1) i r h.1).2]
    linarith [ih (b+1) i r w f h hw (by omega) (by omega)]
  apply (sum_le_sum t).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  have dc (v : ℕ → ℚ) : (∑ i ∈ range m, v i/p) = (∑ i ∈ range m, v i)/p := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [dc (fun i => M i+E),sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul]
  have q : (∑ i ∈ range m, M i) ≤ p*(w:ℚ) := many b m r w f h p
  have u : (m:ℚ) ≤ 16*p := by exact_mod_cast (show m ≤ 16*p by omega)
  have c : ((∑ i ∈ range m, M i) + m*E)/p ≤ (w:ℚ)+16*E := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right u e]
  have d := initial p m (a/16) (by positivity)
  have v := initial (K*w) m 1 (by norm_num)
  change _ ≤ _ + ((w:ℚ)+16*E)
  linarith

theorem improve {a : ℚ} {K : ℕ} (ha : 0 < a) (ih : Smooth a K) :
    ∃ k, Smooth (a*(31/32)) k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (64*(35+66*(K:ℚ))/a)
  rw [div_lt_iff₀ ha] at hk
  refine ⟨k+16,?_⟩
  intro b l r w f h hw hsize hb
  have big : k*w + 16*w ≤ l+r+1 := by rwa [← Nat.add_mul]
  cases b with
  | zero => omega
  | succ b =>
    cases b with
    | zero => omega
    | succ b =>
      let p := (l+r+1)/8
      have hp : 0 < p := by unfold p;omega
      have hq : l+r ≤ 16*p := by unfold p;omega
      have u : 8*(p:ℚ) ≤ l+r+1 := by
        exact_mod_cast (show 8*p ≤ l+r+1 by unfold p;omega)
      have v : (k:ℚ)*w ≤ l+r+1 := by exact_mod_cast (show k*w ≤ l+r+1 by omega)
      have w1 : (1:ℚ) ≤ w := by exact_mod_cast hw
      have z := slide h (l+r)
      have m := side ha.le ih b l r p _ z hw (by omega) hp hq
      have n := side ha.le ih b r l p _ z hw (by omega) hp (by omega)
      have d : ∀ i, Q (b+1) l i (shift f (l+r)) = Q (b+1) i l (shift f (l+r)) :=
        fun i => swap _ _ _ _
      apply le_of_mul_le_mul_left _ (show (0:ℚ)<↑(l+r+1:ℕ) by positivity)
      rw [splitQ]
      simp only [d,Nat.cast_succ,Nat.cast_add,Nat.cast_mul] at m n ⊢
      linarith [(h.1 (l+r)).2, mul_le_mul_of_nonneg_right u ha.le,
        mul_le_mul_of_nonneg_right v ha.le, mul_lt_mul_of_pos_right hk
          (show (0:ℚ)<w by positivity)]

theorem smoothing (ε : ℚ) (he : 0 < ε) : ∃ K, Smooth ε K := by
  have t (n : ℕ) : ∃ K, Smooth ((31/32:ℚ)^n) K := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact ⟨0,fun _ _ _ _ _ h _ _ _ => (bounds _ _ _ h.1).2⟩
    | succ n ih =>
      obtain ⟨K,u⟩ := ih
      rw [pow_succ]
      exact improve (by positivity) u
  obtain ⟨n,d⟩ := exists_pow_lt_of_lt_one he (by norm_num : (31/32:ℚ)<1)
  obtain ⟨K,u⟩ := t n
  exact ⟨K,fun b l r w f h p s m => (u b l r w f h p s m).trans d.le⟩


/-- A coarse point and a point in a refined grid may differ by one coarse cell. -/
def Near (d i j : ℕ) := d*i ≤ j+d ∧ j ≤ d*i+d

def Compare (t : ℕ) (e : ℚ) (N : ℕ) := ∀ b B l r L R d u f g,
  unit f → unit g → 0 < d → 0 < u → t ≤ b → t ≤ B → N ≤ l+r+1 →
  Near d l L → Near d r R →
  (∀ i j, d*i ≤ j+d*(u+2*t) → j ≤ d*i+d*(u+2*t) → f i ≤ g j) →
  Q b l r f ≤ Q B L R g + (t:ℚ)*e + ((3/4:ℚ)^t * 16/u)*↑(l+r+1:ℕ)

theorem start (e : ℚ) : Compare 0 e 0 := by
  intro b B l r L R d u f g hf hg hd hu _ _ _ _ _ h

  have a (x y : ℕ) : f x ≤ g y + (1/((d:ℚ)*u))*y + (1/(u:ℚ))*x := by
    have k := (hf x).2
    have z := (hg y).1
    by_cases small : x ≤ u
    · by_cases sm : y ≤ d*u
      · have q := h x y (by simp; have := Nat.mul_le_mul_left d small;omega) (by simp;omega)
        exact q.trans ((le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
      have s : (1:ℚ) ≤ 1/((d:ℚ)*u)*y := by
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast (show d*u ≤ y by omega)
      linarith [show (0:ℚ) ≤ 1/(u:ℚ)*x by positivity]
    have s : (1:ℚ) ≤ 1/(u:ℚ)*x := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (show u ≤ x by omega)
    linarith [show (0:ℚ) ≤ 1/((d:ℚ)*u)*y by positivity]
  have exp (z l r : ℕ) : Q z l r (fun x => x) ≤ 4*(↑(l+r+1:ℕ):ℚ) := by
    simpa only [Q,zero_add,Nat.cast_zero] using expected z (l+r+1) l (by omega) 0
  let C := Q B L R g + 1/((d:ℚ)*u)*(4*↑(L+R+1:ℕ))
  have v (x : ℕ) : f x ≤ 1*C + 1/(u:ℚ)*x := by
    have w := floor_law B (L+R+1) L (fun y => 1*g y+1/((d:ℚ)*u)*y)
      (f x - 1/(u:ℚ)*x) (fun y => by linarith [a x y])
    rw [linear] at w
    have k := mul_le_mul_of_nonneg_left (exp B L R) (by positivity : 0 ≤ 1/((d:ℚ)*u))
    unfold C Q at *
    linarith
  apply (monotone b (l+r+1) l f (fun x => 1*C + 1/(u:ℚ)*x) v).trans
  rw [linear _ _ _ _ _ (fun _ => C) (fun x => x),const,one_mul]
  have hsize : (↑(L+R+1:ℕ):ℚ) ≤ 3*d*↑(l+r+1:ℕ) := by
    rename_i _ _ _ h1 h2
    unfold Near at h1 h2
    exact_mod_cast (show L+R+1 ≤ 3*d*(l+r+1) by
      rw [mul_assoc 3];simp only [Nat.mul_add,mul_one];omega)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (exp b l r)
    (by positivity : (0:ℚ) ≤ 1/u)) C).trans
  unfold C
  simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero]
  field_simp
  linarith

theorem grids (d m : ℕ) (hd : 0 < d) (f : Stat) :
    ∑ i ∈ range (d*m), f (i/d) = d * ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    have t : (d:ℚ)*f m = ∑ _i ∈ range d, f m := by simp
    rw [t]
    apply sum_congr rfl
    intro i hi
    rw [Nat.mul_add_div hd,Nat.div_eq_of_lt (mem_range.mp hi), add_zero]

theorem pad (d m L : ℕ) (f : Stat) (h : unit f) (u : d*m ≤ L+d) :
    (∑ i ∈ range (d*m), f i) ≤ (∑ i ∈ range L, f i) + d := by
  apply (sum_le_sum_of_subset_of_nonneg (range_mono u) (fun i _ _ => (h i).1)).trans
  rw [sum_range_add]
  have t := sum_le_sum (s:=range d) (fun i _ => (h (L+i)).2)
  simpa using t


def sizeSum (l r : ℕ) : ℚ := ∑ j ∈ range l, (↑(j+r+1:ℕ) : ℚ)

theorem two_sides (l r : ℕ) :
    sizeSum l r + sizeSum r l ≤ 3/4 * (↑(l+r+1:ℕ):ℚ)^2 := by
  simp only [sizeSum,Nat.cast_add,Nat.cast_one,sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul]
  linarith [triangle l,triangle r,sq_nonneg ((l:ℚ)-r)]

theorem strip {t N : ℕ} {e : ℚ} (ih : Compare t e N) (ne : 0 ≤ e)
    (b B l r L R d u : ℕ) (f g : Stat)
    (hf : unit f) (hg : unit g) (hd : 0 < d) (hu : 0 < u) (hb : t ≤ b) (hB : t ≤ B)
    (hl : Near d l L) (hr : Near d r R)
    (close : ∀ i j, d*i ≤ j+d*(u+2*t) → j ≤ d*i+d*(u+2*t) → f i ≤ g j) :
    d * (∑ i ∈ range l, Q b i r f) ≤ (∑ i ∈ range L, Q B i R g) +
      d * ((1+N) + l*((t:ℚ)*e) + ((3/4:ℚ)^t * 16/u)*sizeSum l r) := by
  let F := fun i => Q b i r f
  let G := fun i => Q B i R g
  let k := (3/4:ℚ)^t * 16/u
  have a (j : ℕ) :
      F (j/d) ≤ G j + (pre N 1 (j/d) + t*e + k*↑(j/d+r+1:ℕ)) := by
    have near : Near d (j/d) j := by
      have := Nat.mod_lt j hd
      have := Nat.mod_add_div j d
      unfold Near
      omega
    unfold pre
    split
    · have z : 0 ≤ (t:ℚ)*e + k*↑(j/d+r+1:ℕ) := by unfold k;positivity
      exact (bounds b _ _ hf).2.trans (by
        have : 0 ≤ G j := (bounds B j R hg).1
        linarith)
    · have := ih b B (j/d) r j R d u f g hf hg hd hu hb hB (by omega) near hr close
      simpa [F,G,k,add_assoc] using this
  rw [← grids d l hd (fun i => Q b i r f)]
  apply (sum_le_sum (s:=range (d*l)) (fun i _ => a i)).trans
  rw [sum_add_distrib,grids d l hd (fun i => pre N 1 i + t*e + k*↑(i+r+1:ℕ))]
  have v := pad d l L G (fun i => bounds B i R hg) hl.1
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have w := mul_le_mul_of_nonneg_left (initial N l 1 (by norm_num)) (Nat.cast_nonneg (α:=ℚ) d)
  unfold sizeSum k
  unfold G at *
  push_cast at *
  linarith


theorem refine_step {t N : ℕ} {e : ℚ} (he : 0 < e) (ih : Compare t e N) :
    ∃ M, Compare (t+1) e M := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((5+2*(N:ℚ))/e)
  rw [div_lt_iff₀ he] at hM
  refine ⟨M,?_⟩
  intro b B l r L R d u f g hf hg hd hu hb hB mn hl hr h
  cases b with
  | zero => omega
  | succ b =>
    cases B with
    | zero => omega
    | succ B =>
      have nf : unit (shift f (l+r)) := fun i => hf _
      have ng : unit (shift g (L+R)) := fun i => hg _
      have cl : ∀ i j, d*i ≤ j+d*(u+2*t) → j ≤ d*i+d*(u+2*t) →
          shift f (l+r) i ≤ shift g (L+R) j := by
        intro i j a c
        apply h
        all_goals
          unfold Near at hl hr
          simp only [Nat.mul_add,Nat.mul_one] at *
          omega
      have x := strip ih he.le b B l r L R d u _ _ nf ng hd hu
        (by omega) (by omega) hl hr cl
      have y := strip ih he.le b B r l R L d u _ _ nf ng hd hu
        (by omega) (by omega) hr hl cl
      let n := l+r+1
      let m := L+R+1
      have a : (m:ℚ) ≤ d*(n:ℚ)+2*d := by
        exact_mod_cast (show m ≤ d*n+2*d by
          unfold Near at hl hr
          unfold m n
          simp only [Nat.mul_add,mul_one];omega)
      have w : (5+2*(N:ℚ)) ≤ n*e :=
        hM.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast mn) he.le)
      have z : ∀ i, Q b l i (shift f (l+r)) = Q b i l (shift f (l+r)) := fun i => swap _ _ _ _
      have Z : ∀ i, Q B L i (shift g (L+R)) = Q B i L (shift g (L+R)) := fun i => swap _ _ _ _
      have sf := splitQ b l r f
      have sg := splitQ B L R g
      simp only [z] at sf
      simp only [Z] at sg
      have u1 := mul_le_mul_of_nonneg_left (two_sides l r)
        (by positivity : (0:ℚ) ≤ d*((3/4:ℚ)^t * 16/u))
      have u2 := mul_le_mul_of_nonneg_right a (bounds (B+1) L R hg).1
      have u3 := mul_le_mul_of_nonneg_left (bounds (B+1) L R hg).2 (Nat.cast_nonneg (α:=ℚ) d)
      have u4 := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℚ) d)
      have u5 := mul_le_mul_of_nonneg_left (hf (l+r)).2 (Nat.cast_nonneg (α:=ℚ) d)
      have u6 := (hg (L+R)).1
      have u7 : (0:ℚ) ≤ d*(t*e) := by positivity
      apply le_of_mul_le_mul_left _ (show (0:ℚ) < d*(n:ℚ) by unfold n;positivity)
      have u8 := congrArg (fun v => (d:ℚ)*v) sf
      rw [pow_succ]
      unfold n m at *
      simp only [Nat.cast_add,Nat.cast_one] at u1 u2 u4 sg u8 ⊢
      simp only [div_eq_mul_inv] at u1 x y ⊢
      linarith only [u1,u2,u3,u4,u5,u6,u7,u8,sg,x,y]

theorem refine_all (t : ℕ) (e : ℚ) (he : 0 < e) : ∃ N, Compare t e N := by
  induction t with
  | zero => exact ⟨0,start e⟩
  | succ t ih =>
    obtain ⟨N,h⟩ := ih
    exact refine_step he h


def hit (T : ℕ) : Stat := fun i => if T < i then 1 else 0
def miss (T : ℕ) : Stat := fun i => 1-hit T i
def delayed (T w : ℕ) : Stat := fun i => miss T (i+w)

theorem window {f : Stat} {w : ℕ} (h : unit f)
    (u : ∀ i j, f i ≠ 0 → f j ≠ 0 → i ≤ j → j < i+w) : Band w f := by
  refine ⟨h,fun t a => ?_⟩
  let s := (range t).filter (fun i => f (i+a) ≠ 0)
  have d : s.card ≤ w := by
    by_cases b : s.Nonempty
    · let i := s.min' b
      have m : i ∈ s := min'_mem s b
      have t : s ⊆ Ico i (i+w) := by
        intro j hj
        have q : i ≤ j := min'_le _ _ hj
        have := u _ _ (mem_filter.mp m).2 (mem_filter.mp hj).2 (by omega)
        exact mem_Ico.mpr ⟨q,by omega⟩
      simpa using card_le_card t
    simp [not_nonempty_iff_eq_empty.mp b]
  have v (i) (_ : i ∈ range t) : f (i+a) ≤ if f (i+a) ≠ 0 then 1 else 0 := by
    split
    · exact (h _).2
    · simp_all
  apply (sum_le_sum v).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast d

theorem hit_unit (T) : unit (hit T) := by
  intro i
  unfold hit
  split <;> norm_num

theorem miss_unit (T) : unit (miss T) := by
  intro i
  unfold miss hit
  split <;> norm_num

theorem high_window (T w) : Band w (fun i => hit T i - hit (T+w) i) := by
  apply window
  · intro i
    simp only [hit]
    split_ifs <;> first | norm_num;done | omega
  intro i j h k _
  unfold hit at *
  split_ifs at * <;> first | omega | norm_num at *

theorem low_window (T w) : Band w (fun i => miss T i - delayed T w i) := by
  apply window
  · intro i
    simp only [delayed,miss,hit]
    split_ifs <;> first | norm_num;done | omega
  intro i j h k _
  simp only [delayed,miss,hit] at *
  split_ifs at * <;> first | omega | norm_num at *

theorem sub (b l r) (f g : Stat) :
    Q b l r (fun i => f i-g i) = Q b l r f - Q b l r g := by
  simpa only [Q,one_mul,neg_one_mul,sub_eq_add_neg] using
    linear b (l+r+1) l 1 (-1) f g

theorem complement (b l r T) : Q b l r (miss T) = 1-Q b l r (hit T) := by
  rw [show miss T = (fun i => 1-hit T i) from rfl,
    sub _ _ _ (fun _ => 1) (hit T), Q, const]

theorem mid (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    Near d (n/2) (d*n/2) ∧ Near d (n-n/2-1) (d*n-d*n/2-1) := by
  have a : d*(n/2)*2 ≤ d*n := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have c : d*n ≤ d*(n/2)*2+d := by
    rw [mul_assoc,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have v : d*(n-n/2-1) + d*(n/2)+d = d*n := by
    rw [← Nat.mul_add, ← Nat.mul_succ, show (n-n/2-1+n/2).succ = n by omega]
  unfold Near
  omega


def prob (n T : ℕ) := tail n (n/2) T

theorem actual (n T : ℕ) (h : 0 < n) :
    Q n (n/2) (n-n/2-1) (hit T) = prob n T := by
  rw [Q,show n/2 + (n-n/2-1)+1 = n by omega]
  rfl

theorem compare_prob {t N K : ℕ} {a e : ℚ} (s : Smooth a K) (x : Compare t e N)
    (n d u T : ℕ) (hd : 0 < d) (hu : 0 < u) (hn : 0 < n) (ht : t ≤ n) (hN : N ≤ n)
    (wh : K*(u+2*t) ≤ n) :
    |prob n T - prob (d*n) (d*T)| ≤ a+t*e+((3/4:ℚ)^t *16/u)*n := by
  let w := u+2*t
  let l := n/2
  let r := n-n/2-1
  let L := d*n/2
  let R := d*n-d*n/2-1
  have eq : l+r+1 = n := by unfold l r;omega
  have dn := Nat.le_mul_of_pos_left n hd
  obtain ⟨hl,hr⟩ := mid n d hn hd
  have u1 := s n l r w _ (high_window T w) (by unfold w;omega) (by rw [eq]; exact wh)
    eq.le
  have u2 := s n l r w _ (low_window T w) (by unfold w;omega) (by rw [eq];exact wh)
    eq.le
  have v1 := x n (d*n) l r L R d u (hit (T+w)) (hit (d*T))
    (hit_unit _) (hit_unit _) hd hu ht (ht.trans dn) (hN.trans eq.ge) hl hr
    (fun i j p _ => by
      have t : T+w < i → d*T < j := by
        intro z
        have y := Nat.mul_lt_mul_of_pos_left z hd
        rw [Nat.mul_add] at y
        unfold w at y
        omega
      unfold hit
      split_ifs <;> first | norm_num;done | omega)
  have v2 := x n (d*n) l r L R d u (delayed T w) (miss (d*T))
    (fun _ => miss_unit _ _) (miss_unit _) hd hu ht (ht.trans dn) (hN.trans eq.ge) hl hr
    (fun i j _ p => by
      have t : i+w ≤ T → j ≤ d*T := by
        intro z
        have y := Nat.mul_le_mul_left d z
        rw [Nat.mul_add] at y
        unfold w at y
        omega
      unfold delayed miss hit
      split_ifs <;> first | norm_num;done | omega)
  rw [sub _ _ _ (hit T) (hit (T+w))] at u1
  rw [sub _ _ _ (miss T) (delayed T w),complement] at u2
  rw [eq] at v1
  rw [eq,complement] at v2
  rw [← actual n T hn, ← actual (d*n) _ (by omega)]
  unfold l r L R at *
  rw [abs_le]
  constructor <;> linarith


theorem uniform (a : ℚ) (ha : 0 < a) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ M, ∀ d > 0, ∀ T,
      |prob n T - prob (d*n) (d*T)| ≤ 3*a := by
  obtain ⟨K,s⟩ := smoothing a ha
  let D := 2*(K+1)
  have hD : 0 < D := by unfold D;omega
  obtain ⟨t,z⟩ := exists_pow_lt_of_lt_one
    (show (0:ℚ) < a/(32*D) by positivity) (show (3/4:ℚ)<1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at z
  let e := a/((t:ℚ)+1)
  have he : 0 < e := by unfold e;positivity
  obtain ⟨N,x⟩ := refine_all t e he
  refine ⟨N+t+D+2*K*(2*t),by omega,?_⟩
  intro n hn d hd T
  let u := n/D
  have hu : 0 < u := Nat.div_pos (by omega) hD
  have p : D*u ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have r : n ≤ 2*D*u := by
    have m : n = D*u + n%D := (Nat.div_add_mod n D).symm
    have v := Nat.mod_lt n hD
    have c := Nat.le_mul_of_pos_right D hu
    rw [mul_assoc]
    omega
  have c : K*(u+2*t) ≤ n := by
    unfold D at p
    rw [mul_assoc,add_mul,one_mul] at p
    rw [mul_assoc 2 K] at hn
    rw [mul_add]
    omega
  have b := compare_prob s x n d u T hd hu (by omega) (by omega) (by omega) c
  have v : (t:ℚ)*e ≤ a := by
    have : ((t:ℚ)+1)*e = a := mul_div_cancel₀ _ (by positivity : (t:ℚ)+1 ≠ 0)
    linarith
  have k : (↑n:ℚ) ≤ 2*D*u := by exact_mod_cast r
  have q : ((3/4:ℚ)^t *16/u)*n ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have j := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (3/4:ℚ)^t *16)
    linarith [mul_lt_mul_of_pos_right z (show (0:ℚ)<u by positivity)]
  linarith

open Filter Topology
def normalized (C n : ℕ) : ℝ := (prob n (C*n) : ℚ)

theorem convergence (C : ℕ) :
    ∃ p : ℝ, Tendsto (normalized C) atTop (𝓝 p) ∧
      (1/(4*((3:ℝ)*C+1)))^(3*C+1) ≤ p ∧ 0 < p := by
  have cauchy : CauchySeq (normalized C) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨a,h,g⟩ := exists_rat_btwn (show (0:ℝ)<ε/6 by positivity)
    have ha : (0:ℚ)<a := by exact_mod_cast h
    obtain ⟨M,hm,H⟩ := uniform a ha
    refine ⟨M,fun n hn m hm' => ?_⟩
    have x := H n hn m (by omega) (C*n)
    have y := H m hm' n (by omega) (C*m)
    rw [show n*(C*m) = m*(C*n) by ring, mul_comm n m] at y
    have z : |prob n (C*n) - prob m (C*m)| ≤ 6*a := by
      rw [abs_le] at x y ⊢
      constructor <;> linarith
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (show (6:ℝ)*a < ε by linarith)
    unfold normalized
    exact_mod_cast z
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete cauchy
  have lo : (1/(4*((3:ℝ)*C+1)))^(3*C+1) ≤ p := by
    apply ge_of_tendsto hp
    filter_upwards [eventually_ge_atTop (4*(3*C+1))] with n hn
    unfold normalized prob
    have v := (Rat.cast_le (K:=ℝ)).mpr (QuickTail.median C n hn).2
    push_cast at v
    exact v
  exact ⟨p,hp,lo,lt_of_lt_of_le (by positivity) lo⟩



noncomputable def threshold (C : ℝ) (n : ℕ) := ⌊C*n⌋₊
noncomputable def survival (C : ℝ) (n : ℕ) : ℝ := (prob n (threshold C n) : ℚ)

theorem monoT (n u v : ℕ) (h : u ≤ v) : prob n v ≤ prob n u := by
  refine monotone n n _ (hit v) (hit u) ?_
  intro i
  unfold hit
  split_ifs <;> first | norm_num;done | omega

theorem bracket (C : ℝ) (hc : 0 ≤ C) (n d : ℕ) (hd : 0 < d) :
    d*threshold C n ≤ threshold C (d*n) ∧ threshold C (d*n) ≤ d*(threshold C n+1) := by
  have p := Nat.floor_le (show 0 ≤ C*n by positivity)
  have q := Nat.lt_floor_add_one (C*n)
  unfold threshold
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left p (by positivity)
  apply le_of_lt
  rw [Nat.floor_lt (by positivity)]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_left_comm C]
  exact mul_lt_mul_of_pos_left q (by positivity)

theorem refine_real (a : ℚ) (ha : 0 < a) :
    ∃ M : ℕ, 0 < M ∧ ∀ n ≥ M, ∀ d > 0, ∀ C : ℝ, 0 ≤ C →
      |survival C n - survival C (d*n)| ≤ 4*(a:ℝ) := by
  obtain ⟨K,s⟩ := smoothing a ha
  obtain ⟨M,hM,h⟩ := uniform a ha
  refine ⟨M+K, by omega, ?_⟩
  intro n hn d hd C hc
  let T := threshold C n
  obtain ⟨i,j⟩ := bracket C hc n d hd
  have c := monoT (d*n) _ _ i
  have b := monoT (d*n) _ _ j
  have v := h n (by omega) d hd T
  have w := h n (by omega) d hd (T+1)
  have z : prob n T - prob n (T+1) ≤ a := by
    have t := s n (n/2) (n-n/2-1) 1 _ (high_window T 1) (by decide)
      (by omega) (by omega)
    rw [sub _ _ _ (hit T) (hit (T+1)),actual n _ (by omega),actual n _ (by omega)] at t
    exact t
  have res : |prob n (threshold C n)-prob (d*n) (threshold C (d*n))| ≤ 4*a := by
    rw [abs_le] at v w ⊢
    unfold T at v w z
    constructor <;> linarith
  unfold survival
  exact_mod_cast res

theorem uniform_tail (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M,
    ∀ C : ℝ, 0 ≤ C → dist (survival C n) (survival C m) < ε := by
  obtain ⟨a,h,g⟩ := exists_rat_btwn (show (0:ℝ)<ε/8 by positivity)
  have ha : (0:ℚ)<a := by exact_mod_cast h
  obtain ⟨M,hm,H⟩ := refine_real a ha
  refine ⟨M,fun n hn m hm' C hc => ?_⟩
  have x := H n hn m (by omega) C hc
  have y := H m hm' n (by omega) C hc
  rw [mul_comm n m] at y
  rw [Real.dist_eq,abs_lt]
  rw [abs_le] at x y
  constructor <;> linarith

theorem positive_limit (C : ℝ) (hc : 0 ≤ C) :
    ∃ p : ℝ, Tendsto (survival C) atTop (𝓝 p) ∧
      (1/(4*((3:ℝ)*⌈C⌉₊+1)))^(3*⌈C⌉₊+1) ≤ p ∧ 0 < p := by
  have u : CauchySeq (survival C) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨M,h⟩ := uniform_tail ε he
    exact ⟨M,fun n hn m hm => h n hn m hm C hc⟩
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete u
  obtain ⟨q,hq,lo,pos⟩ := convergence ⌈C⌉₊
  have z : q ≤ p := by
    apply le_of_tendsto_of_tendsto hq hp
    filter_upwards with n
    have w : threshold C n ≤ ⌈C⌉₊*n := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
    exact Rat.cast_le.mpr (monoT n _ _ w)
  exact ⟨p,hp,lo.trans z,pos.trans_le z⟩

end AlgorithmAnalysis.QuickLimit
