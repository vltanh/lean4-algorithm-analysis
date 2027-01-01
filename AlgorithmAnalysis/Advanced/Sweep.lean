module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith

/-! Bentley--Ottmann in general position, using regular vertical sections
between events. A crossing can be treated as a change to one key.
The dictionary maintains future intersections of adjacent pairs only. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Sweep
open Finset
structure Segment where
  l : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
abbrev Lines := ℕ → Segment
variable {s : Finset ℕ} {f : Lines} {x u : ℝ} {i j k : ℕ}

def live (s : Finset ℕ) (f : Lines) (x : ℝ) (i : ℕ) :=
  i ∈ s ∧ (f i).l < x ∧ x < (f i).r
def y (f : Lines) (x : ℝ) (i : ℕ) := (f i).a*x+(f i).b
def hit (s : Finset ℕ) (f : Lines) (x : ℝ) (i j : ℕ) :=
  live s f x i ∧ live s f x j ∧ i ≠ j ∧ y f x i = y f x j
def regular (s : Finset ℕ) (f : Lines) (x : ℝ) :=
  ∀ ⦃i j⦄, live s f x i → live s f x j → y f x i = y f x j → i = j
def between (f : Lines) (x : ℝ) (i k j : ℕ) :=
  y f x i < y f x k ∧ y f x k < y f x j
def near (s : Finset ℕ) (f : Lines) (x : ℝ) (i j : ℕ) :=
  live s f x i ∧ live s f x j ∧ y f x i < y f x j ∧
    ∀ k, live s f x k → ¬between f x i k j

def edges (s : Finset ℕ) (f : Lines) (x : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (s ×ˢ s).filter fun p => near s f x p.1 p.2

theorem edge : (i,j) ∈ edges s f x ↔ near s f x i j := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2, fun h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨h.1.1,h.2.1.1⟩,h⟩⟩

theorem uniqueR (r : regular s f x) (h : near s f x i j) (g : near s f x i k) :
    j = k := by
  rcases lt_trichotomy (y f x j) (y f x k) with e|e|e
  · exact (g.2.2.2 j h.2.1 ⟨h.2.2.1,e⟩).elim
  · exact r h.2.1 g.2.1 e
  exact (h.2.2.2 k g.2.1 ⟨g.2.2.1,e⟩).elim

theorem uniqueL (r : regular s f x) (h : near s f x j i) (g : near s f x k i) :
    j = k := by
  rcases lt_trichotomy (y f x j) (y f x k) with e|e|e
  · exact (h.2.2.2 k g.1 ⟨e,g.2.2.1⟩).elim
  · exact r h.1 g.1 e
  exact (g.2.2.2 j h.1 ⟨e,h.2.2.1⟩).elim

theorem capacity (r : regular s f x) : (edges s f x).card ≤ s.card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨i,j⟩ h
    exact (edge.mp h).1.1
  rintro ⟨i,j⟩ h ⟨k,l⟩ g (e : i=k)
  subst k
  exact Prod.ext rfl (uniqueR r (edge.mp h) (edge.mp g))

structure Patch (s : Finset ℕ) (f : Lines) (x u : ℝ) (k : ℕ) : Prop where
  membership : ∀ i, i ≠ k → (live s f x i ↔ live s f u i)
  order : ∀ i j, i ≠ k → j ≠ k → live s f x i → live s f x j →
    (y f x i < y f x j ↔ y f u i < y f u j)

theorem bridge (p : Patch s f x u k) (h : near s f u i j)
    (a : i ≠ k) (b : j ≠ k) (g : ¬near s f x i j) :
    near s f x i k ∧ near s f x k j := by
  have I := (p.membership i a).mpr h.1
  have J := (p.membership j b).mpr h.2.1
  have e := (p.order i j a b I J).mpr h.2.2.1
  have lone : ∀ l, live s f x l → between f x i l j → l = k := by
    intro l L d
    by_contra n
    exact h.2.2.2 l ((p.membership l n).mp L) ⟨(p.order i l a n I L).mp d.1,
      (p.order l j n b L J).mp d.2⟩
  have w : ∃ l, live s f x l ∧ between f x i l j := by
    by_contra! v
    exact g ⟨I,J,e,v⟩
  obtain ⟨l,L,d⟩ := w
  obtain rfl := lone l L d
  refine ⟨⟨I,L,d.1,?_⟩,⟨L,J,d.2,?_⟩⟩
  · intro z Z t
    exact (ne_of_lt t.2) (congrArg (y f x) (lone z Z ⟨t.1,t.2.trans d.2⟩))
  intro z Z t
  exact (ne_of_gt t.1) (congrArg (y f x) (lone z Z ⟨d.1.trans t.1,t.2⟩))

theorem changes (p : Patch s f x u k) (r : regular s f x) (q : regular s f u) :
    (edges s f u \ edges s f x).card ≤ 3 := by
  classical
  let D := edges s f u \ edges s f x
  let A := D.filter fun z => z.1=k
  let B := D.filter fun z => z.2=k
  let C := D.filter fun z => z.1≠k ∧ z.2≠k
  have ha : A.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨i,j⟩ h ⟨l,m⟩ g
    obtain ⟨h,(e : i=k)⟩ := mem_filter.mp h
    obtain ⟨g,(v : l=k)⟩ := mem_filter.mp g
    subst i l
    exact Prod.ext rfl (uniqueR q (edge.mp (mem_sdiff.mp h).1) (edge.mp (mem_sdiff.mp g).1))
  have hb : B.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨i,j⟩ h ⟨l,m⟩ g
    obtain ⟨h,(e : j=k)⟩ := mem_filter.mp h
    obtain ⟨g,(v : m=k)⟩ := mem_filter.mp g
    subst j m
    exact Prod.ext (uniqueL q (edge.mp (mem_sdiff.mp h).1) (edge.mp (mem_sdiff.mp g).1)) rfl
  have hc : C.card ≤ 1 := by
    have aux : ∀ i j, (i,j) ∈ C → near s f x i k ∧ near s f x k j := by
      intro i j h
      obtain ⟨g,a,b⟩ := mem_filter.mp h
      exact bridge p (edge.mp (mem_sdiff.mp g).1) a b (mt edge.mpr (mem_sdiff.mp g).2)
    apply card_le_one.mpr
    rintro ⟨i,j⟩ h ⟨l,m⟩ g
    exact Prod.ext (uniqueL r (aux i j h).1 (aux l m g).1)
      (uniqueR r (aux i j h).2 (aux l m g).2)
  have sub : D ⊆ A ∪ B ∪ C := by
    intro z h
    simp only [A,B,C,mem_union,mem_filter,h,true_and]
    tauto
  exact (card_le_card sub).trans (by
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega)

def endpoint (s : Finset ℕ) (f : Lines) (t : ℝ) :=
  ∃ i ∈ s, (f i).l = t ∨ (f i).r = t

def event (s : Finset ℕ) (f : Lines) (t : ℝ) :=
  endpoint s f t ∨ ∃ i j, hit s f t i j

def queued (s : Finset ℕ) (f : Lines) (x t : ℝ) :=
  endpoint s f t ∨ ∃ i j, near s f x i j ∧ hit s f t i j

theorem ordered (xu : x < u) (a : live s f x i) (b : live s f x j)
    (c : live s f u i) (d : live s f u j)
    (e : y f x i < y f x j)
    (quiet : ∀ t, x < t → t < u → ¬ hit s f t i j) :
    y f u i ≤ y f u j := by
  by_contra! n
  have co : Continuous fun t => y f t i - y f t j :=
    ((continuous_const.mul continuous_id').add continuous_const).sub
      ((continuous_const.mul continuous_id').add continuous_const)
  obtain ⟨t,⟨l,r⟩,v⟩ := intermediate_value_Ioo xu.le co.continuousOn
    (show 0 ∈ Set.Ioo (y f x i-y f x j) (y f u i-y f u j) from
      ⟨sub_neg.mpr e,sub_pos.mpr n⟩)
  exact quiet t l r ⟨⟨a.1,a.2.1.trans l,r.trans c.2.2⟩,
    ⟨b.1,b.2.1.trans l,r.trans d.2.2⟩,fun w => e.ne (congrArg (y f x) w),sub_eq_zero.mp v⟩

theorem first (xu : x < u)
    (a : hit s f u i j) (e : y f x i < y f x j)
    (quiet : ∀ t, x < t → t < u → ¬event s f t)
    (off : ∀ l ∈ s, (f l).l ≠ x ∧ (f l).r ≠ u)
    (simple : ∀ l, hit s f u i l → l = j) : near s f x i j := by
  have back : ∀ l, live s f u l → live s f x l := by
    intro l g
    refine ⟨g.1,?_,xu.trans g.2.2⟩
    exact lt_of_le_of_ne (le_of_not_gt fun w =>
      quiet _ w g.2.1 (.inl ⟨l,g.1,.inl rfl⟩)) (off l g.1).1
  have A := back i a.1
  have B := back j a.2.1
  refine ⟨A,B,e,?_⟩
  intro l L h
  have D : live s f u l := by
    refine ⟨L.1,L.2.1.trans xu,?_⟩
    exact lt_of_le_of_ne (le_of_not_gt fun w =>
      quiet _ L.2.2 w (.inl ⟨l,L.1,.inr rfl⟩)) (off l L.1).2.symm
  have H := ordered xu A L a.1 D h.1 (fun t l' r' z => quiet t l' r' (.inr ⟨_,_,z⟩))
  have K := ordered xu L B D a.2.1 h.2 (fun t l' r' z => quiet t l' r' (.inr ⟨_,_,z⟩))
  have W : hit s f u i l := ⟨a.1,D,fun v => h.1.ne (congrArg (y f x) v),
    le_antisymm H (K.trans_eq a.2.2.2.symm)⟩
  exact h.2.ne (congrArg (y f x) (simple _ W))

theorem next_event (xu : x < u) (r : regular s f x)
    (quiet : ∀ t, x < t → t < u → ¬event s f t)
    (start : ∀ l ∈ s, (f l).l ≠ x)
    (simple : ∀ i j l, hit s f u i j → hit s f u i l → l = j) :
    event s f u ↔ queued s f x u := by
  constructor
  · intro h
    by_cases b : endpoint s f u
    · exact .inl b
    obtain ⟨i,j,a⟩ := h.resolve_left b
    have off : ∀ l ∈ s, (f l).l ≠ x ∧ (f l).r ≠ u := fun l g =>
      ⟨start l g, fun w => b ⟨l,g,.inr w⟩⟩
    have back : ∀ l, live s f u l → live s f x l := by
      intro l g
      exact ⟨g.1,lt_of_le_of_ne (le_of_not_gt fun w =>
        quiet _ w g.2.1 (.inl ⟨l,g.1,.inl rfl⟩)) (start l g.1),xu.trans g.2.2⟩
    have h' : hit s f u j i := ⟨a.2.1,a.1,a.2.2.1.symm,a.2.2.2.symm⟩
    rcases lt_or_gt_of_ne (mt (r (back i a.1) (back j a.2.1)) a.2.2.1) with e|e
    · exact .inr ⟨i,j, first xu a e quiet off (fun l => simple i j l a),a⟩
    exact .inr ⟨j,i,first xu h' e quiet off (fun l => simple j i l h'),h'⟩
  rintro (b|⟨i,j,_,a⟩)
  · exact .inl b
  exact .inr ⟨i,j,a⟩

theorem local_step (xu : x < u) (q : regular s f x) (r : regular s f u)
    (ends : ∀ i ∈ s, i ≠ k → ((f i).l ≤ u → (f i).l < x) ∧
      (x < (f i).r → u < (f i).r))
    (cross : ∀ t, x < t → t < u → ∀ i j, hit s f t i j → i=k ∨ j=k) :
    Patch s f x u k := by
  have live' : ∀ i, i ≠ k → (live s f x i ↔ live s f u i) := by
    intro i a
    exact ⟨fun h => ⟨h.1,h.2.1.trans xu,(ends i h.1 a).2 h.2.2⟩,
      fun h => ⟨h.1,(ends i h.1 a).1 h.2.1.le,xu.trans h.2.2⟩⟩
  refine ⟨live',?_⟩
  intro i j a b I J
  have U := (live' i a).mp I
  have V := (live' j b).mp J
  constructor
  · intro h
    refine lt_of_le_of_ne (ordered xu I J U V h ?_) (fun e => h.ne (congrArg (y f x) (r U V e)))
    exact fun t l v z => (cross t l v i j z).elim a b
  intro h
  by_contra! v
  rcases v.eq_or_lt with e|e
  · exact h.ne (congrArg (y f u) (q J I e).symm)
  exact h.not_ge (ordered xu J I V U e (fun t l v z => (cross t l v j i z).elim b a))

theorem reverse_patch (p : Patch s f x u k) : Patch s f u x k :=
  ⟨fun i a => (p.membership i a).symm,fun i j a b h g =>
    (p.order i j a b ((p.membership i a).mpr h) ((p.membership j b).mpr g)).symm⟩

def edits (s : Finset ℕ) (f : Lines) (x : ℝ) : List ℝ → ℕ
  | [] => 0
  | u :: us => (edges s f u \ edges s f x).card +
      (edges s f x \ edges s f u).card + edits s f u us

def trace (s : Finset ℕ) (f : Lines) (x : ℝ) : List ℝ → Prop
  | [] => True
  | u :: us => regular s f u ∧ (∃ k, Patch s f x u k) ∧ trace s f u us

theorem updates {xs : List ℝ} (r : regular s f x) (t : trace s f x xs) :
    edits s f x xs ≤ 6 * xs.length := by
  induction xs generalizing x with
  | nil => simp [edits]
  | cons u us ih =>
    obtain ⟨q,⟨k,h⟩,w⟩ := t
    have := ih q w
    have := changes h r q
    have := changes (reverse_patch h) q r
    simp only [edits,List.length_cons]
    omega

/-- Two endpoint insertions per segment, one extraction and up to two
status updates per event, and one queue edit per adjacency change. -/
def work (s : Finset ℕ) (f : Lines) (x : ℝ) (xs : List ℝ) (height : ℕ) :=
  (2*s.card + 3*xs.length + edits s f x xs) * height

theorem budget {xs : List ℝ} {z : ℕ} (r : regular s f x) (t : trace s f x xs)
    (n : xs.length ≤ 2*s.card+z) (height : ℕ) :
    work s f x xs height ≤ (20*s.card+9*z)*height := by
  apply Nat.mul_le_mul_right
  have := updates r t
  omega
end AlgorithmAnalysis.Sweep
