module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Simultaneous growth for Steiner forest. Each contraction changes
the current partition and subtracts a cut price. On return, keep
the contracted edge only if the remaining edges need it. -/
@[expose] public noncomputable section
namespace AlgorithmAnalysis.Steiner
open Finset
open scoped Classical

structure Network (V E : Type) where
  a : E → V
  b : E → V
  demand : V → V → Prop

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E) (p : V → V)

def Closed (s : Finset E) (f : V → Bool) :=
  (∀ u v, p u=p v → f u=f v) ∧ ∀ e ∈ s, f (G.a e)=f (G.b e)
def Feasible (s : Finset E) := ∀ f, Closed G p s f →
  ∀ u v, G.demand u v → f u=f v
def Minimal (s : Finset E) := Feasible G p s ∧ ∀ e ∈ s, ¬Feasible G p (s.erase e)
def Forest (s : Finset E) := ∀ e ∈ s, ∃ f, Closed G p (s.erase e) f ∧
  f (G.a e) ≠ f (G.b e)

def merge (e : E) (v : V) := if p v = p (G.a e) then p (G.b e) else p v

def active (x : V) := ∃ u v, G.demand u v ∧ p u ≠ p v ∧ (p u=x ∨ p v=x)
def hits (e : E) (x : V) := p (G.a e)=x ∨ p (G.b e)=x
def incident (s : Finset E) (x : V) := s.filter fun e => hits G p e x

variable {G p} {s t : Finset E} {e : E} {x : V}

omit [DecidableEq V] [DecidableEq E] in
theorem sub (h : Feasible G p s) (m : s ⊆ t) : Feasible G p t :=
  fun f a => h f ⟨a.1,fun i b => a.2 i (m b)⟩

omit [DecidableEq V] in
theorem acyclic (h : Minimal G p s) : Forest G p s := by
  intro e m
  by_contra! q
  apply h.2 e m
  intro f a
  refine h.1 f ⟨a.1,fun i b => ?_⟩
  by_cases d : i=e
  · subst i; exact q f a
  exact a.2 _ (mem_erase.mpr ⟨d,b⟩)

omit [DecidableEq V] in
theorem distinct (h : Minimal G p s) (m : e ∈ s) : p (G.a e) ≠ p (G.b e) := by
  obtain ⟨f,a,b⟩ := acyclic h e m
  exact fun z => b (a.1 _ _ z)

theorem contract (G : Network V E) (p : V → V) (e : E) (s : Finset E) :
    Feasible G (merge G p e) s ↔ Feasible G p (insert e s) := by
  have z (f : V → Bool) : Closed G (merge G p e) s f ↔ Closed G p (insert e s) f := by
    simp only [Closed,merge,Finset.forall_mem_insert]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨fun u v m => a u v (by rw [m]),a _ _ (by simp),b⟩
    rintro ⟨a,h,b⟩
    refine ⟨fun u v m => ?_,b⟩
    split_ifs at m <;> grind
  simp only [Feasible,z]

theorem contracted (h : Minimal G p s) (m : e ∈ s) : Minimal G (merge G p e) (s.erase e) := by
  refine ⟨(contract _ _ _ _).mpr (by rw [insert_erase m]; exact h.1),?_⟩
  intro i b u
  obtain ⟨l,k⟩ := mem_erase.mp b
  apply h.2 i k
  exact sub ((contract _ _ _ _).mp u) (by intro a; simp; grind)

omit [DecidableEq E] in
theorem touched (h : Feasible G p s) (u : active G p x) : (incident G p s x).Nonempty := by
  by_contra z
  let f := fun i => decide (p i=x)
  have c : Closed G p s f := by
    refine ⟨fun i j e => by simp [f,e],fun e m => ?_⟩
    have a : ¬hits G p e x := fun w => z ⟨_,mem_filter.mpr ⟨m,w⟩⟩
    unfold hits at a
    simp only [f]; grind
  obtain ⟨i,j,d,l,b⟩ := u
  have := h f c i j d
  unfold f at this
  grind

theorem internal (h : Minimal G p s) (u : ¬active G p x) (w : (incident G p s x).Nonempty) :
    2 ≤ (incident G p s x).card := by
  by_contra! small
  obtain ⟨e,m⟩ := w
  obtain ⟨a,b⟩ := mem_filter.mp m
  apply h.2 e a
  intro f c i j d
  let y := if p (G.a e) = x then G.b e else G.a e
  let g := fun v => if p v=x then f y else f v
  have q : Closed G p s g := by
    refine ⟨fun v w l => by simp [g,l,c.1 v w l],fun t k => ?_⟩
    by_cases r : t=e
    · subst t
      unfold hits at b
      simp only [g,y]; split_ifs <;> grind
    have o : ¬hits G p t x := fun z =>
      r (card_le_one.mp (show (incident G p s x).card ≤ 1 by omega) t (mem_filter.mpr ⟨k,z⟩) e m)
    have l := c.2 t (mem_erase.mpr ⟨r,k⟩)
    unfold hits at o
    simp only [g]; grind
  by_cases r : p i=p j
  · exact c.1 _ _ r
  have l : ¬(p i=x ∨ p j=x) := fun z => u ⟨i,j,d,r,z⟩
  have q' := h.1 g q i j d
  unfold g at q'
  grind

variable [Fintype V]
def support (G : Network V E) (p : V → V) (s : Finset E) :=
  univ.filter fun x => (incident G p s x).Nonempty

theorem sparse {p : V → V} {s : Finset E} (h : Minimal G p s) : s.card ≤ (support G p s).card := by
  rcases s.eq_empty_or_nonempty with rfl|⟨e,m⟩
  · simp
  have b : support G (merge G p e) (s.erase e) ⊆ (support G p s).erase (p (G.a e)) := by
    intro x a
    obtain ⟨j,t⟩ := (mem_filter.mp a).2
    obtain ⟨l,r⟩ := mem_filter.mp t
    have u := distinct h m
    have d := (mem_erase.mp l).2
    simp only [hits,merge] at r
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · split_ifs at r <;> grind
    · by_cases q : p (G.b e)=x
      · exact ⟨e,mem_filter.mpr ⟨m,Or.inr q⟩⟩
      exact ⟨j,mem_filter.mpr ⟨d,by unfold hits; split_ifs at r <;> grind⟩⟩
  have a := (sparse (contracted h m)).trans (card_le_card b)
  have t : p (G.a e) ∈ support G p s :=
    mem_filter.mpr ⟨mem_univ _,e,mem_filter.mpr ⟨m,Or.inl rfl⟩⟩
  have := card_erase_add_one m
  have := card_erase_add_one t
  omega
termination_by s.card
decreasing_by exact card_erase_lt_of_mem m

def live (G : Network V E) (p : V → V) := univ.filter (active G p)
def cross (G : Network V E) (p : V → V) (e : E) := p (G.a e) ≠ p (G.b e)
def touch (G : Network V E) (p : V → V) (e : E) (x : V) :=
  cross G p e ∧ hits G p e x
def rate (G : Network V E) (p : V → V) (e : E) :=
  ((live G p).filter (touch G p e)).card

omit [DecidableEq E] [DecidableEq V] in
theorem doubleCount (G : Network V E) (p : V → V) (s : Finset E) :
    ∑ e ∈ s, rate G p e =
    ∑ x ∈ live G p, (incident G p (s.filter (cross G p)) x).card := by
  have b (x) : incident G p (s.filter (cross G p)) x = s.filter (fun e => touch G p e x) := by
    ext; simp only [incident,mem_filter]; unfold touch; tauto
  simp only [rate,b,card_filter]
  rw [sum_comm]

omit [DecidableEq E] in
theorem handshake (G : Network V E) (p : V → V) (s : Finset E) :
    ∑ x ∈ support G p s, (incident G p s x).card ≤ 2*s.card := by
  simp only [incident,card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ s, 2 := by
      apply sum_le_sum
      intro e _
      rw [←card_filter]
      have u : (support G p s).filter (hits G p e) ⊆
          ({p (G.a e),p (G.b e)} : Finset V) := by intro i; simp [hits]; grind
      exact (card_le_card u).trans (by
        exact (card_insert_le _ _).trans (by simp))
    _ = _ := by simp [mul_comm]

omit [DecidableEq E] in
theorem enough (h : Feasible G p s) :
    (live G p).card ≤ ∑ e ∈ s, rate G p e := by
  have f : Feasible G p (s.filter (cross G p)) := by
    intro g a
    refine h g ⟨a.1,fun e b => ?_⟩
    by_cases w : p (G.a e)=p (G.b e)
    · exact a.1 _ _ w
    exact a.2 _ (mem_filter.mpr ⟨b,w⟩)
  rw [doubleCount]
  simpa using sum_le_sum (s:=live G p) (fun x l =>
    show 1 ≤ (incident G p (s.filter (cross G p)) x).card from
      card_pos.mpr (touched f (mem_filter.mp l).2))

theorem degree (h : Minimal G p s) : ∑ e ∈ s, rate G p e ≤ 2*(live G p).card := by
  have z : live G p ⊆ support G p s := fun x m =>
    mem_filter.mpr ⟨mem_univ _,touched h.1 (mem_filter.mp m).2⟩
  have l := handshake G p s
  have r := sparse h
  have e := sum_sdiff z (f:=fun x => (incident G p s x).card)
  have b : 2*(support G p s \ live G p).card ≤
      ∑ x ∈ support G p s \ live G p, (incident G p s x).card := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x m
    exact internal h (fun a => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,a⟩))
      (mem_filter.mp (mem_sdiff.mp m).1).2
  have q := card_sdiff_add_card_eq_card z
  have w : s.filter (cross G p) = s := filter_eq_self.mpr fun _ m => distinct h m
  rw [doubleCount,w]
  omega

omit [Fintype V] in
theorem trim (h : Minimal G (merge G p e) s) :
    Minimal G p (if Feasible G p s then s else insert e s) := by
  split
  · next l =>
    refine ⟨l,fun i m a => h.2 i m ((contract _ _ _ _).mpr (sub a (subset_insert _ _)))⟩
  next l =>
    refine ⟨(contract _ _ _ _).mp h.1,fun i m a => ?_⟩
    by_cases d : i=e
    · subst i; exact l (sub a (by intro x; simp))
    apply h.2 i ((mem_insert.mp m).resolve_left d)
    exact (contract _ _ _ _).mpr (sub a (by intro x; simp; grind))

variable [Fintype E]
def eligible (G : Network V E) (p : V → V) :=
  univ.filter fun e => 0 < rate G p e

def ratio (G : Network V E) (p : V → V) (c : E → ℝ) (e : E) := c e / rate G p e
def raise (G : Network V E) (p : V → V) (c : E → ℝ) (d : ℝ) (e : E) :=
  c e - d * rate G p e

def grow (G : Network V E) : ℕ → (V → V) → (E → ℝ) → Finset E
  | 0,_,_ => ∅
  | k+1,p,c =>
    if a : (eligible G p).Nonempty then
      let e := ((eligible G p).exists_min_image (ratio G p c) a).choose
      let d := ratio G p c e
      let s := grow G k (merge G p e) (raise G p c d)
      if Feasible G p s then s else insert e s
    else ∅

variable {c : E → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem fewer (l : 0 < rate G p e) :
    (univ.image (merge G p e)).card < (univ.image p).card := by
  obtain ⟨i,m⟩ := card_pos.mp l
  have u : p (G.a e) ≠ p (G.b e) := (mem_filter.mp m).2.1
  have b : univ.image (merge G p e) ⊆ (univ.image p).erase (p (G.a e)) := by
    intro i a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    rw [merge]
    split
    · exact mem_erase.mpr ⟨Ne.symm u,mem_image_of_mem _ (mem_univ _)⟩
    · next r => exact mem_erase.mpr ⟨r,mem_image_of_mem _ (mem_univ _)⟩
  exact (card_le_card b).trans_lt (card_erase_lt_of_mem (mem_image_of_mem _ (mem_univ _)))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem charge (G : Network V E) (p : V → V) (s : Finset E) (c : E → ℝ) (d : ℝ) :
    ∑ i ∈ s, c i = (∑ i ∈ s, raise G p c d i) + d * ∑ i ∈ s, (rate G p i : ℝ) := by
  simp [raise,sum_sub_distrib,mul_sum]

omit [Fintype E] in
theorem pay (h : Minimal G p s) (m : Feasible G p t)
    (c : E → ℝ) (d : ℝ) (l : 0 ≤ d)
    (u : (∑ i ∈ s, raise G p c d i) ≤ 2 * ∑ i ∈ t, raise G p c d i) :
    ∑ i ∈ s, c i ≤ 2 * ∑ i ∈ t, c i := by
  have q : (∑ i ∈ s, (rate G p i : ℝ)) ≤ 2 * ∑ i ∈ t, (rate G p i : ℝ) := by
    exact_mod_cast (degree h).trans (Nat.mul_le_mul_left 2 (enough m))
  rw [charge G p s c d,charge G p t c d]
  linarith only [u,mul_le_mul_of_nonneg_left q l]

omit [DecidableEq E] [DecidableEq V] in
theorem residual (z : ∀ i, 0 ≤ c i) (a : e ∈ eligible G p)
    (l : ∀ i ∈ eligible G p, ratio G p c e ≤ ratio G p c i) :
    let d := ratio G p c e
    0 ≤ d ∧ raise G p c d e = 0 ∧ ∀ i, 0 ≤ raise G p c d i := by
  have b : 0 < rate G p e := (mem_filter.mp a).2
  refine ⟨div_nonneg (z _) (by positivity),?_,?_⟩
  · simp only [raise,ratio,div_mul_cancel₀ _ (show (rate G p e:ℝ) ≠ 0 by positivity),sub_self]
  intro i
  rw [raise]
  by_cases r : rate G p i = 0
  · simp [r,z]
  exact sub_nonneg.mpr ((le_div_iff₀ (show 0 < (rate G p i : ℝ) by positivity)).mp
    (l i (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero r⟩)))

theorem approx (p : V → V) (k : ℕ) (fuel : (univ.image p).card ≤ k)
    (z : ∀ i, 0 ≤ c i) (m : Feasible G p t) :
    Minimal G p (grow G k p c) ∧ ∑ i ∈ grow G k p c, c i ≤ 2 * ∑ i ∈ t, c i := by
  have base (f : Feasible G p ∅) : Minimal G p ∅ ∧ ∑ i ∈ (∅ : Finset E), c i ≤
      2 * ∑ i ∈ t, c i := ⟨⟨f,by simp⟩,by simp; exact sum_nonneg (fun i _ => z i)⟩
  induction k generalizing c p with
  | zero =>
    apply base
    intro f h i j d
    have b := card_pos.mpr (show (univ.image p).Nonempty from ⟨_,mem_image_of_mem _ (mem_univ i)⟩)
    omega
  | succ k ih =>
    rw [grow]
    split
    · next a =>
      let e := ((eligible G p).exists_min_image (ratio G p c) a).choose
      let d := ratio G p c e
      let c' := raise G p c d
      let s := grow G k (merge G p e) c'
      obtain ⟨u,v⟩ := ((eligible G p).exists_min_image (ratio G p c) a).choose_spec
      obtain ⟨l,b,r⟩ := residual z u v
      have q := fewer (G:=G) (p:=p) (e:=e) (mem_filter.mp u).2
      obtain ⟨w,y⟩ := ih (merge G p e) (by omega) r
        ((contract _ _ _ _).mpr (sub m (subset_insert _ _))) (by
          intro h; exact ⟨⟨h,by simp⟩,by simp; exact sum_nonneg (fun i _ => r i)⟩)
      refine ⟨trim w,pay (trim w) m c d l ?_⟩
      change (∑ i ∈ (if Feasible G p s then s else insert e s), c' i) ≤ _
      change (∑ i ∈ s, c' i) ≤ _ at y
      split
      · exact y
      by_cases l : e ∈ s
      · rw [insert_eq_of_mem l]; exact y
      rw [sum_insert l,show c' e=0 from b,zero_add]; exact y
    · next h =>
      apply base
      have b : (live G p).card = 0 := by
        have a := enough m
        have l (i : E) : rate G p i = 0 := by
          by_contra! z
          exact h ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero z⟩⟩
        simpa [l] using a
      intro f d i j w
      apply d.1
      by_contra r
      have u : p i ∈ live G p := mem_filter.mpr ⟨mem_univ _,i,j,w,r,Or.inl rfl⟩
      simp [card_eq_zero.mp b] at u

def solve (G : Network V E) (c : E → ℝ) := grow G (Fintype.card V) id c

theorem guarantee (z : ∀ i, 0 ≤ c i) (m : Feasible G id t) :
    Feasible G id (solve G c) ∧ Forest G id (solve G c) ∧
      ∑ i ∈ solve G c, c i ≤ 2 * ∑ i ∈ t, c i := by
  obtain ⟨h,q⟩ := approx id _ (card_le_univ _) z m
  exact ⟨h.1,acyclic h,q⟩

def Edge (G : Network V E) (s : Finset E) (i j : V) :=
  ∃ e ∈ s, G.a e=i ∧ G.b e=j

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem connects (G : Network V E) (s : Finset E) (i j : V) :
    Relation.EqvGen (Edge G s) i j ↔ ∀ f, Closed G id s f → f i=f j := by
  constructor
  · intro r f h
    induction r with
    | rel x y w =>
      obtain ⟨e,m,rfl,rfl⟩ := w
      exact h.2 e m
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  intro h
  let f := fun x => decide (Relation.EqvGen (Edge G s) i x)
  have q : Closed G id s f := by
    refine ⟨fun _ _ e => congrArg f e,?_⟩
    intro e m
    have a : Relation.EqvGen (Edge G s) (G.a e) (G.b e) :=
      .rel _ _ ⟨e,m,rfl,rfl⟩
    have b : Relation.EqvGen (Edge G s) i (G.a e) ↔ Relation.EqvGen (Edge G s) i (G.b e) :=
      ⟨fun r => .trans _ _ _ r a,fun r => .trans _ _ _ r (.symm _ _ a)⟩
    simp [f,b]
  have r : f i = true := decide_eq_true (Relation.EqvGen.refl _)
  exact of_decide_eq_true ((h f q).symm.trans r)

theorem paths (z : ∀ i, 0 ≤ c i) (m : Feasible G id t) :
    (∀ i j, G.demand i j → Relation.EqvGen (Edge G (solve G c)) i j) ∧
    ∀ e ∈ solve G c, ¬Relation.EqvGen (Edge G ((solve G c).erase e)) (G.a e) (G.b e) := by
  obtain ⟨w,d,_⟩ := guarantee z m
  refine ⟨fun i j a => (connects _ _ i j).mpr (fun f h => w f h i j a),?_⟩
  intro e b r
  obtain ⟨f,h,u⟩ := d e b
  exact u ((connects _ _ _ _).mp r f h)

end AlgorithmAnalysis.Steiner
