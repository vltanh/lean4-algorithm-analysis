module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Log

/-! Closest pair on labelled points. Equal coordinates and distance
ties are permitted. A positive initial upper bound can be obtained
from the coordinate bounding box. Zero stops all future grid work. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Closest
open Finset
abbrev Plane := ℝ × ℝ
abbrev Points := ℕ → Plane
variable {P : Points} {a b : Plane} {s t : Finset ℕ} {R h x y : ℝ} {i j : ℕ}

def sq (a b : Plane) := (a.1-b.1)^2+(a.2-b.2)^2
def cell (h x : ℝ) := ⌊2*x / Real.sqrt h⌋
def within (h x y : ℝ) := cell h x ≤ cell h y + 2 ∧ cell h y ≤ cell h x + 2

theorem slab (e : 0<h) (x : ℝ) :
    (cell h x:ℝ) * Real.sqrt h ≤ 2*x ∧ 2*x < ((cell h x:ℝ)+1)*Real.sqrt h :=
  ⟨(le_div_iff₀ (Real.sqrt_pos_of_pos e)).mp (Int.floor_le _),
   (div_lt_iff₀ (Real.sqrt_pos_of_pos e)).mp (Int.lt_floor_add_one _)⟩

theorem nearby (e : (x-y)^2<h) : within h x y := by
  have p : 0<h := (sq_nonneg _).trans_lt e
  have r := Real.sqrt_pos_of_pos p
  have m := Real.sq_sqrt p.le
  have q := slab p x
  have t := slab p y
  constructor
  · by_contra! g
    have v : (cell h y:ℝ)+3≤cell h x := by exact_mod_cast (show cell h y+3≤cell h x by omega)
    have l : Real.sqrt h ≤ x-y := by nlinarith [mul_le_mul_of_nonneg_right v r.le]
    nlinarith [mul_self_le_mul_self r.le l]
  by_contra! g
  have v : (cell h x:ℝ)+3≤cell h y := by exact_mod_cast (show cell h x+3≤cell h y by omega)
  have l : Real.sqrt h ≤ y-x := by nlinarith [mul_le_mul_of_nonneg_right v r.le]
  nlinarith [mul_self_le_mul_self r.le l]

theorem same (p : 0<h) (u : cell h x=cell h y) : 4*(x-y)^2 < h := by
  have l := slab p x
  rw [u] at l
  have r := slab p y
  have a : 0 < Real.sqrt h - 2*(x-y) := by nlinarith
  have b : 0 < Real.sqrt h + 2*(x-y) := by nlinarith
  nlinarith [mul_pos a b,Real.sq_sqrt p.le]

def Separated (P : Points) (s : Finset ℕ) (h : ℝ) :=
  ∀ i∈s, ∀ j∈s, i≠j → h ≤ sq (P i) (P j)

def band (h : ℝ) (a b : Plane) := within h a.1 b.1 ∧ within h a.2 b.2

theorem packing (p : 0<h) (l : Separated P s h)
    (e : ∀ i∈s, band h a (P i)) : s.card ≤ 25 := by
  let f := fun i => ((cell h (P i).1+2-cell h a.1).toNat,(cell h (P i).2+2-cell h a.2).toNat)
  suffices u : s.card ≤ ((range 5) ×ˢ (range 5)).card by simpa using u
  apply card_le_card_of_injOn f
  · intro i m
    have := e i m
    simp only [band,within] at this
    simp [f]; omega
  intro i m j w r
  by_contra z
  have q := e i m
  have u := e j w
  simp only [band,within] at q u
  simp only [f,Prod.mk.injEq] at r
  have g := same (x:=(P i).1) (y:=(P j).1) p (by omega)
  have d := same (x:=(P i).2) (y:=(P j).2) p (by omega)
  have t := l i m j w z
  unfold sq at t; linarith

def pairs (s : Finset ℕ) := (s ×ˢ s).filter (fun e => e.1≠e.2)
def best (P : Points) (R : ℝ) (E : Finset (ℕ × ℕ)) :=
  (insert R (E.image fun e => sq (P e.1) (P e.2))).min' (by simp)
def optimum (P : Points) (R : ℝ) (s : Finset ℕ) := best P R (pairs s)

theorem best_le (P : Points) (R : ℝ) (E : Finset (ℕ × ℕ)) : best P R E ≤ R :=
  min'_le _ _ (mem_insert_self _ _)

theorem candidate {E : Finset (ℕ × ℕ)} (e : (i,j)∈E) :
    best P R E ≤ sq (P i) (P j) :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨_,e,rfl⟩))

theorem floor_bound {E : Finset (ℕ × ℕ)} (a : h≤R)
    (b : ∀ i j, (i,j)∈E → h≤sq (P i) (P j)) : h ≤ best P R E := by
  apply le_min'
  intro y v
  rcases mem_insert.mp v with rfl|v
  · exact a
  obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp v
  exact b i j m

theorem spec (P : Points) (R : ℝ) (s : Finset ℕ) : Separated P s (optimum P R s) :=
  fun i l j r e => candidate (by simp [pairs,l,r,e])

theorem lower (a : h≤R) (l : Separated P s h) : h ≤ optimum P R s :=
  floor_bound a (by
    intro i j e
    simp [pairs] at e; exact l i e.1.1 j e.1.2 e.2)

theorem chosen (P : Points) (R : ℝ) (s : Finset ℕ) :
    optimum P R s = R ∨ ∃ i∈s, ∃ j∈s, i≠j ∧ optimum P R s=sq (P i) (P j) := by
  have e : optimum P R s ∈ insert R ((pairs s).image fun v => sq (P v.1) (P v.2)) :=
    min'_mem _ (by simp)
  rcases mem_insert.mp e with q|q
  · exact .inl q
  obtain ⟨⟨i,j⟩,v,l⟩ := mem_image.mp q
  simp [pairs] at v
  exact .inr ⟨i,v.1.1,j,v.1.2,v.2,l.symm⟩


open scoped Classical
theorem swap (x y : Plane) : sq x y=sq y x := by unfold sq; ring

def neighbors (P : Points) (s : Finset ℕ) (h : ℝ) (i : ℕ) :=
  s.filter fun j => 0<h ∧ band h (P i) (P j)

def grid (P : Points) (R : ℝ) (s : Finset ℕ) (i : ℕ) :=
  let d := optimum P R s
  best P d ((neighbors P s d i).image fun j => (i,j))

theorem bounded (P : Points) (s : Finset ℕ) (h : ℝ) (i : ℕ)
    (u : Separated P s h) : (neighbors P s h i).card ≤ 25 := by
  by_cases p : 0<h
  · exact packing (a:=P i) p (fun _ r _ t =>
      u _ (mem_filter.mp r).1 _ (mem_filter.mp t).1) (fun _ t => (mem_filter.mp t).2.2)
  simp [neighbors,p]

theorem update (P : Points) (R : ℝ) (e : i∉s) :
    grid P R s i = optimum P R (insert i s) := by
  let d := optimum P R s
  let t := optimum P R (insert i s)
  have h : grid P R s i ≤ d := best_le _ _ _
  have w (j : ℕ) (m : j∈s) : grid P R s i ≤ sq (P i) (P j) := by
    by_cases r : sq (P i) (P j) < d
    · have f := sq_nonneg ((P i).1-(P j).1)
      have g := sq_nonneg ((P i).2-(P j).2)
      unfold sq at r
      have z : j∈neighbors P s d i :=
        mem_filter.mpr ⟨m,by linarith,nearby (by linarith),nearby (by linarith)⟩
      exact candidate (mem_image.mpr ⟨j,z,rfl⟩)
    exact h.trans (le_of_not_gt r)
  apply le_antisymm
  · apply lower (h.trans (best_le _ _ _))
    intro x l y r n
    rcases mem_insert.mp l with rfl|a <;> rcases mem_insert.mp r with rfl|b
    · contradiction
    · exact w _ b
    · rw [swap]; exact w _ a
    exact h.trans (spec P R s x a y b n)
  apply floor_bound
  · exact lower (best_le _ _ _) (fun _ a _ b => spec P R _ _ (mem_insert_of_mem a)
      _ (mem_insert_of_mem b))
  intro x y m
  obtain ⟨j,r,q⟩ := mem_image.mp m
  cases q
  have a := (mem_filter.mp r).1
  exact spec P R _ _ (mem_insert_self _ _) _ (mem_insert_of_mem a) (by rintro rfl; contradiction)

def rebuild (P : Points) (R : ℝ) (s : Finset ℕ) :=
  s.filter fun i => optimum P R s < optimum P R (s.erase i)

theorem backwards (P : Points) (R : ℝ) (s : Finset ℕ) : (rebuild P R s).card ≤ 2 := by
  rcases chosen P R s with h|⟨i,a,j,b,c,d⟩
  · have z : rebuild P R s=∅ := by
      apply eq_empty_of_forall_notMem
      intro k e
      exact (mem_filter.mp e).2.not_ge ((best_le _ _ _).trans_eq h.symm)
    simp [z]
  have sub : rebuild P R s ⊆ {i,j} := by
    intro k l
    by_contra m
    simp at m
    have u := spec P R (s.erase k) i (mem_erase.mpr ⟨Ne.symm m.1,a⟩)
      j (mem_erase.mpr ⟨Ne.symm m.2,b⟩) c
    exact (mem_filter.mp l).2.not_ge (u.trans_eq d.symm)
  exact (card_le_card sub).trans (by simp [c])

def expected (P : Points) (R : ℝ) (s : Finset ℕ) : ℝ :=
  if z : 0<s.card then
    51 + (rebuild P R s).card +
      (∑ i∈s.attach, expected P R (s.erase i.val)) / s.card
  else 0
termination_by s.card
decreasing_by rw [card_erase_of_mem (Subtype.property _)]; omega

theorem average (P : Points) (R : ℝ) (s : Finset ℕ) : expected P R s ≤ 53*s.card := by
  rw [expected]
  split
  next h =>
    have e : (0:ℝ)<s.card := by exact_mod_cast h
    have w : (∑ i∈s.attach, expected P R (s.erase i.val)) ≤
        ∑ _i∈s.attach, 53*((s.card:ℝ)-1) := by
      apply sum_le_sum
      intro i _
      have g := average P R (s.erase i.val)
      rwa [card_erase_of_mem i.property,Nat.cast_sub h,Nat.cast_one] at g
    rw [sum_const,card_attach,nsmul_eq_mul] at w
    have y := (div_le_iff₀ e).mpr (w.trans_eq (mul_comm _ _))
    have b : ((rebuild P R s).card:ℝ)≤2 := by exact_mod_cast backwards P R s
    linarith
  simp
termination_by s.card
decreasing_by rw [card_erase_of_mem (Subtype.property _)]; omega


/-- The deterministic scan needs only a filtered right strip and
a moving vertical window. The proof uses floors for packing only. -/
def window (P : Points) (t : Finset ℕ) (x h : ℝ) (i : ℕ) :=
  t.filter fun j => (x-(P j).1)^2<h ∧ ((P i).2-(P j).2)^2<h

def strip (P : Points) (s t : Finset ℕ) (x h : ℝ) :=
  (s ×ˢ t).filter fun e => e.2∈window P t x h e.1

theorem window_bound (l : Separated P t h) (x : ℝ) (i : ℕ) :
    (window P t x h i).card ≤ 25 := by
  by_cases d : 0<h
  · exact packing (a:=(x,(P i).2)) d (fun _ m _ v =>
      l _ (mem_filter.mp m).1 _ (mem_filter.mp v).1) (fun _ u =>
        ⟨nearby (mem_filter.mp u).2.1,nearby (mem_filter.mp u).2.2⟩)
  have z : window P t x h i=∅ := by
    apply eq_empty_of_forall_notMem
    intro j m
    exact d ((sq_nonneg _).trans_lt (mem_filter.mp m).2.1)
  simp [z]

theorem combine (d : Disjoint s t)
    (e : ∀ i∈s, ∀ j∈t, (P i).1≤x ∧ x≤(P j).1)
    (l : h=min (optimum P R s) (optimum P R t)) :
    best P h (strip P s t x h)=optimum P R (s∪t) ∧
    (∑ i∈s, (window P t x h i).card) ≤ 25*s.card := by
  have u : h≤optimum P R s := l.le.trans (min_le_left _ _)
  have v : h≤optimum P R t := l.le.trans (min_le_right _ _)
  have f := best_le P h (strip P s t x h)
  have w (i j : ℕ) (a : i∈s) (b : j∈t) : best P h (strip P s t x h) ≤ sq (P i) (P j) := by
    by_cases q : sq (P i) (P j)<h
    · obtain ⟨r,m⟩ := e i a j b
      unfold sq at q
      apply candidate
      have z : (x-(P j).1)^2 < h := by
        nlinarith [sq_nonneg ((P i).2-(P j).2),
          mul_self_le_mul_self (sub_nonneg.mpr m) (sub_le_sub_left r (P j).1)]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,mem_filter.mpr
        ⟨b,z,by linarith [sq_nonneg ((P i).1-(P j).1)]⟩⟩
    exact f.trans (le_of_not_gt q)
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · apply lower (f.trans (u.trans (best_le _ _ _)))
    intro i a j b z
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact f.trans (u.trans (spec P R s _ a _ b z))
    · exact w _ _ a b
    · rw [swap]; exact w _ _ b a
    exact f.trans (v.trans (spec P R t _ a _ b z))
  · apply floor_bound
    · rw [l]
      apply le_min
      · exact lower (best_le _ _ _) (fun _ a _ b => spec P R _ _ (mem_union_left _ a)
          _ (mem_union_left _ b))
      exact lower (best_le _ _ _) (fun _ a _ b => spec P R _ _ (mem_union_right _ a)
        _ (mem_union_right _ b))
    intro i j a
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp a).1
    exact spec P R _ _ (mem_union_left _ a) _ (mem_union_right _ b)
      (by intro e; exact disjoint_left.mp d (e ▸ a) b)
  have q : Separated P t h := fun _ a _ b z => v.trans (spec P R _ _ a _ b z)
  exact (sum_le_sum (fun i _ => window_bound q x i)).trans (by simp [Nat.mul_comm])

def xorder (P : Points) (i j : ℕ) := (P i).1≤(P j).1
def yorder (P : Points) (i j : ℕ) := decide ((P i).2≤(P j).2)
def divider (P : Points) (t : Finset ℕ) :=
  if e : t.Nonempty then t.inf' e (fun i => (P i).1) else 0

structure Answer where
  ys : List ℕ
  bestSq : ℝ
  events : ℕ

def divide (P : Points) (R : ℝ) : ℕ → List ℕ → Answer
  | 0,l => ⟨l,R,0⟩
  | d+1,l =>
    let a := divide P R d (l.take (l.length/2))
    let b := divide P R d (l.drop (l.length/2))
    let x := divider P b.ys.toFinset
    let h := min a.bestSq b.bestSq
    let w := ∑ i∈a.ys.toFinset, (window P b.ys.toFinset x h i).card
    ⟨a.ys.merge b.ys (yorder P),best P h (strip P a.ys.toFinset b.ys.toFinset x h),
      a.events+b.events+6*l.length+w⟩

theorem deterministic (P : Points) (R : ℝ) (d : ℕ) (l : List ℕ) (s : l.Nodup)
    (o : l.Pairwise (xorder P)) (a : l.length≤2^d) :
    let z := divide P R d l
    z.bestSq=optimum P R l.toFinset ∧ z.ys.Perm l ∧ z.ys.Pairwise (fun i j => yorder P i j) ∧
    z.events ≤ 31*d*l.length := by
  induction d generalizing l with
  | zero =>
    rw [pow_zero] at a
    have e : pairs l.toFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨i,j⟩ h
      simp [pairs] at h
      have := (List.toFinset_card_le l).trans a
      exact h.2 (card_le_one.mp this i (List.mem_toFinset.mpr h.1.1) j (List.mem_toFinset.mpr h.1.2))
    refine ⟨le_antisymm ?_ (best_le _ _ _),List.Perm.refl _,?_,by simp [divide]⟩
    · apply floor_bound le_rfl; simp [e]
    exact List.pairwise_iff_getElem.mpr (by intro i j g u v; simp [divide] at g u; omega)
  | succ d ih =>
    let i := l.take (l.length/2)
    let j := l.drop (l.length/2)
    let A := divide P R d i
    let B := divide P R d j
    have q : i++j=l := List.take_append_drop ..
    have L : i.length=l.length/2 := by simp [i]; omega
    have D : j.length=l.length-l.length/2 := by simp [j]
    rw [pow_succ] at a
    obtain ⟨f,g,m⟩ := List.pairwise_append.mp (show (i++j).Pairwise (xorder P) by rwa [q])
    obtain ⟨u,v,k⟩ := List.nodup_append.mp (show (i++j).Nodup by rwa [q])
    obtain ⟨a1,a2,a3,a4⟩ := ih i u f (by omega)
    obtain ⟨b1,b2,b3,b4⟩ := ih j v g (by omega)
    have e : A.ys.toFinset=i.toFinset := by ext; simp only [List.mem_toFinset]; exact a2.mem_iff
    have t : B.ys.toFinset=j.toFinset := by ext; simp only [List.mem_toFinset]; exact b2.mem_iff
    have dis : Disjoint A.ys.toFinset B.ys.toFinset := by
      rw [e,t,disjoint_left]; simp; exact fun _ z h => k _ z _ h rfl
    have line (r) (h : r∈A.ys.toFinset) (s) (w : s∈B.ys.toFinset) :
        (P r).1≤divider P B.ys.toFinset ∧ divider P B.ys.toFinset≤(P s).1 := by
      rw [divider,dite_eq_left (show B.ys.toFinset.Nonempty from ⟨s,w⟩)]
      refine ⟨le_inf' _ _ (fun y l => ?_),inf'_le _ w⟩
      rw [e,List.mem_toFinset] at h; rw [t,List.mem_toFinset] at l
      exact m r h y l
    obtain ⟨c,b⟩ := combine dis line (h:=min A.bestSq B.bestSq) (R:=R)
      (by rw [e,t]; exact congrArg₂ min a1 b1)
    have w : A.ys.toFinset ∪ B.ys.toFinset=l.toFinset := by rw [e,t,← List.toFinset_append,q]
    rw [w] at c
    refine ⟨c,(List.merge_perm_append _).trans ((a2.append b2).trans (List.Perm.of_eq q)),?_,?_⟩
    · exact List.pairwise_merge (le:=yorder P) (fun i j k h l => decide_eq_true
        (le_trans (of_decide_eq_true h) (of_decide_eq_true l)))
        (fun i j => by simp [yorder,le_total]) _ _ a3 b3
    change A.events+B.events+6*l.length+_ ≤ _
    rw [e,List.toFinset_card_of_nodup u] at b
    rw [e]
    change A.events ≤ _ at a4; change B.events ≤ _ at b4
    have v : i.length+j.length=l.length := by omega
    nlinarith


theorem answer (i j : ℕ) (a : i∈s) (b : j∈s) (m : i≠j) (e : sq (P i) (P j)<R) :
    (∃ u∈s, ∃ v∈s, u≠v ∧ optimum P R s=sq (P u) (P v)) ∧
    Separated P s (optimum P R s) ∧ expected P R s ≤ 53*s.card := by
  have z := spec P R s
  exact ⟨(chosen P R s).resolve_left ((z _ a _ b m).trans_lt e).ne,z,average P R s⟩

theorem sorted_scan (P : Points) (R : ℝ) (l : List ℕ) (s : l.Nodup)
    (o : l.Pairwise (xorder P)) :
    let z := divide P R (Nat.log 2 l.length + 1) l
    z.bestSq=optimum P R l.toFinset ∧ z.ys.Perm l ∧ z.ys.Pairwise (fun i j => yorder P i j) ∧
    z.events ≤ 31*(Nat.log 2 l.length+1)*l.length :=
  deterministic _ _ _ _ s o (Nat.lt_pow_succ_log_self (by decide) _).le

end AlgorithmAnalysis.Closest
end
