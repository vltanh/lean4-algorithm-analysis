module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! Weighted simple paths and cycles of a nonnegative rational flow.
Lists record the most recent arc first. A repeated arrival closes
a cycle. When no flow leaves the source, conservation prevents any
remaining positive walk from stopping at the sink. -/
@[expose] public section
namespace AlgorithmAnalysis.FlowPieces
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Edges (V : Type) := List (V × V)
abbrev Matrix (V : Type) := V → V → ℚ

def net (f : Matrix V) (x : V) := (∑ y, f x y) - ∑ y, f y x

structure Valid (f : Matrix V) (s t : V) : Prop where
  nn : ∀ x y, 0 ≤ f x y
  start : ∀ x, f x s = 0
  stop : ∀ x, f t x = 0
  conserve : ∀ x, x ≠ s → x ≠ t → net f x = 0

inductive Walk (f : Matrix V) (r : V) : V → Edges V → Prop
  | base : Walk f r r []
  | push {x y es} (w : Walk f r x es) (h : 0 < f x y) : Walk f r y ((x,y)::es)

def Simple (es : Edges V) := (es.map Prod.snd).Nodup

variable {s t x y r : V} {f : Matrix V} {es : Edges V}

omit [Fintype V] [DecidableEq V] in
theorem live (w : Walk f r x es) : ∀ e ∈ es, 0 < f e.1 e.2 := by
  induction w with
  | base => simp
  | push _ p ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl|m
    · exact p
    · exact ih e m

omit [Fintype V] [DecidableEq V] in
theorem suffix (w : Walk f r x es) (a : Simple es) (h : y ∈ es.map Prod.snd) :
    ∃ p, Walk f y x p ∧ Simple p ∧ y ∉ p.map Prod.snd ∧ (p.map Prod.snd) ⊆ (es.map Prod.snd) := by
  induction w with
  | base => simp at h
  | @push u v l w p ih =>
    rcases List.mem_cons.mp h with eq|b
    · subst y; exact ⟨[],.base,by simp [Simple],by simp,by simp⟩
    · by_cases e : y=v
      · subst y; exact ⟨[],.base,by simp [Simple],by simp,by simp⟩
      obtain ⟨z,g,nd,ne,sub⟩ := ih (List.nodup_cons.mp a).2 b
      have nv : v ∉ z.map Prod.snd := by
        have fresh := (List.nodup_cons.mp a).1
        exact fun hv => fresh (sub hv)
      exact ⟨_,.push g p,List.nodup_cons.mpr ⟨nv,nd⟩,by simp [e,ne],List.cons_subset_cons _ sub⟩

theorem balance (h : Valid f s t) (ne : s ≠ t) :
    (∑ v, f s v) = ∑ v, f v t := by
  have z : ∑ i, net f i = 0 := by
    unfold net
    rw [sum_sub_distrib,sum_comm]
    exact sub_self _
  have eq (i : V) : net f i =
      (if i=s then net f s else 0) + (if i=t then net f t else 0) := by
    by_cases a : i=s
    · subst i; simp [ne]
    by_cases b : i=t
    · subst i; simp [ne.symm]
    simp [a,b,h.conserve i a b]
  rw [sum_congr rfl (fun i _ => eq i)] at z
  rw [sum_add_distrib] at z
  simpa [net,h.start,h.stop,sub_eq_zero,← sub_eq_add_neg] using z

omit [DecidableEq V] in
theorem flows (h : Valid f s t) {u : V} (p : 0 < f u x) :
    0 < ∑ y, f y x := by
  exact p.trans_le (single_le_sum (f := fun y => f y x) (fun i _ => h.nn i x) (mem_univ u))

def Piece (f : Matrix V) (s t : V) (es : Edges V) :=
  es ≠ [] ∧ Simple es ∧ (Walk f s t es ∨ ∃ r, Walk f r r es)


theorem extend (h : Valid f s t) (root : r=s ∨ (∑ y, f y t)=0)
    (w : Walk f r x es) (a : Simple es) (ready : ∃ y, 0 < f x y)
    (fuel : ℕ) (room : Fintype.card V < fuel+es.length) :
    ∃ p, Piece f s t p := by
  induction fuel generalizing x es with
  | zero =>
    have e := List.Nodup.length_le_card a
    rw [List.length_map] at e
    omega
  | succ b ih =>
    obtain ⟨y,p⟩ := ready
    by_cases seen : y ∈ es.map Prod.snd
    · obtain ⟨l,path,nd,fresh,_⟩ := suffix w a seen
      exact ⟨(x,y)::l,by simp,List.nodup_cons.mpr ⟨fresh,nd⟩,.inr ⟨_,.push path p⟩⟩
    have ok : Simple ((x,y)::es) := List.nodup_cons.mpr ⟨seen,a⟩
    have incoming := flows h p
    by_cases e : y=t
    · subst y
      rcases root with rfl|z
      · exact ⟨_,by simp,ok,.inl (.push w p)⟩
      · exact (incoming.ne' z).elim
    have ne : y ≠ s := by rintro rfl; rw [h.start] at p; exact lt_irrefl _ p
    have eq := sub_eq_zero.mp (h.conserve y ne e)
    obtain ⟨z,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ((incoming.trans_eq eq.symm).ne')
    exact ih (.push w p) ok ⟨z,lt_of_le_of_ne (h.nn y z) (Ne.symm nz)⟩
      (by rw [List.length_cons]; omega)

def support (f : Matrix V) := (univ : Finset (V × V)).filter fun e => 0 < f e.1 e.2

theorem find (h : Valid f s t) (ne : s ≠ t) (u : (support f).Nonempty) :
    ∃ p, Piece f s t p := by
  by_cases z : ∃ y, 0 < f s y
  · exact extend h (.inl rfl) .base (by simp [Simple]) z (Fintype.card V+1) (by simp)
  obtain ⟨⟨x,y⟩,e⟩ := u
  have zero : (∑ i, f i t) = 0 := by
    rw [← balance h ne]
    exact sum_eq_zero fun i _ => le_antisymm (le_of_not_gt fun p => z ⟨i,p⟩) (h.nn s i)
  exact extend h (.inr zero) (r := x) .base (by simp [Simple])
    ⟨y,(mem_filter.mp e).2⟩ (Fintype.card V+1) (by simp)

def part (es : Edges V) (a : ℚ) (i j : V) := if (i,j) ∈ es then a else 0

theorem divergence (w : Walk f r x es) (a : Simple es) (d : ℚ) (i : V) :
    net (part es d) i = (if i=r then d else 0) - (if i=x then d else 0) := by
  induction w with
  | base => simp [part,net]
  | @push u v l w p ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp a
    have miss : (u,v) ∉ l := fun e => fresh (List.mem_map_of_mem e)
    have add (x y : V) : part ((u,v)::l) d x y = part l d x y +
        (if x=u then if y=v then d else 0 else 0) := by
      by_cases ex : x=u
      · by_cases ey : y=v
        · subst x; subst y; simp [part,miss]
        · simp [part,ex,ey]
      · simp [part,ex]
    have q := ih nd
    unfold net at *
    simp_rw [add]
    rw [sum_add_distrib,sum_add_distrib]
    have g : (∑ j, if i=u then (if j=v then d else 0) else 0) =
        if i=u then d else 0 := by by_cases e : i=u <;> simp [e]
    rw [g]
    simp
    linarith


def rest (f : Matrix V) (es : Edges V) (d : ℚ) : Matrix V :=
  fun i j => f i j - part es d i j

theorem remove (h : Valid f s t) (c : Piece f s t es) :
    ∃ d, 0 < d ∧ Valid (rest f es d) s t ∧
      (∀ i j, rest f es d i j ≤ f i j) ∧ (support (rest f es d)).card < (support f).card := by
  have pos : ∀ e ∈ es, 0 < f e.1 e.2 := by
    rcases c.2.2 with w|⟨_,w⟩ <;> exact live w
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil es c.1
  obtain ⟨⟨u,v⟩,a,b⟩ := exists_min_image es.toFinset (fun e => f e.1 e.2)
    ⟨x,List.mem_toFinset.mpr hx⟩
  have w : 0 < f u v := pos _ (List.mem_toFinset.mp a)
  have lo (i j : V) : rest f es (f u v) i j ≤ f i j := by
    simp only [rest,part]
    split <;> linarith
  have nn (i j : V) : 0 ≤ rest f es (f u v) i j := by
    rw [rest,part]
    split
    next z => exact sub_nonneg.mpr (b (i,j) (List.mem_toFinset.mpr z))
    next => simpa using h.nn i j
  refine ⟨_,w,⟨nn,fun i => le_antisymm ((lo i s).trans_eq (h.start i)) (nn _ _),
    fun i => le_antisymm ((lo t i).trans_eq (h.stop i)) (nn _ _),?_⟩,lo,?_⟩
  · intro i is it
    have z : net (part es (f u v)) i = 0 := by
      rcases c.2.2 with w|⟨_,w⟩ <;> rw [divergence w c.2.1] <;> simp [is,it]
    have q := h.conserve i is it
    unfold net at z q ⊢
    unfold rest
    rw [sum_sub_distrib,sum_sub_distrib]
    linarith
  · apply card_lt_card
    constructor
    · intro e m
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp m).2.trans_le (lo _ _))⟩
    · intro sub
      have m : (u,v) ∈ support f := mem_filter.mpr ⟨mem_univ _,w⟩
      have k := (mem_filter.mp (sub m)).2
      simp [rest,part,List.mem_toFinset.mp a] at k

omit [Fintype V] [DecidableEq V] in
theorem lift {g : Matrix V} (le : ∀ i j, g i j ≤ f i j) (p : Piece g s t es) :
    Piece f s t es := by
  have a (r x : V) (u : Edges V) (w : Walk g r x u) : Walk f r x u := by
    induction w with
    | base => exact .base
    | push _ pos ih => exact .push ih (pos.trans_le (le _ _))
  exact ⟨p.1,p.2.1,p.2.2.imp (a _ _ _) (fun ⟨r,w⟩ => ⟨r,a _ _ _ w⟩)⟩

abbrev Terms (V : Type) := List (Edges V × ℚ)
def reconstruct (l : Terms V) (x y : V) :=
  (l.map fun p => part p.1 p.2 x y).sum
def length (l : Terms V) := (l.map (fun p => p.1.length)).sum

theorem decompose {f : Matrix V} (h : Valid f s t) (ne : s ≠ t) :
    ∃ l : Terms V, (∀ c ∈ l, Piece f s t c.1 ∧ 0 < c.2) ∧
      (∀ i j, reconstruct l i j = f i j) ∧
      l.length ≤ (support f).card ∧ length l ≤ Fintype.card V*l.length := by
  by_cases nonempty : (support f).Nonempty
  · obtain ⟨p,a⟩ := find h ne nonempty
    obtain ⟨d,b,z,u,k⟩ := remove h a
    obtain ⟨l,w,q,m,g⟩ := decompose z ne
    refine ⟨(p,d)::l,?_,?_,?_,?_⟩
    · intro c e
      rcases List.mem_cons.mp e with rfl|v
      · exact ⟨a,b⟩
      · exact ⟨lift u (w _ v).1,(w _ v).2⟩
    · intro i j
      change part p d i j + reconstruct l i j = _
      rw [q,rest]
      linarith
    · rw [List.length_cons]; omega
    · have r := List.Nodup.length_le_card a.2.1
      rw [List.length_map] at r
      rw [List.length_cons,Nat.mul_succ]
      change p.length + length l ≤ _
      omega
  · refine ⟨[],by simp,?_,by simp,by simp [length]⟩
    intro i j
    exact le_antisymm (h.nn _ _) (le_of_not_gt fun z =>
      nonempty ⟨(i,j),mem_filter.mpr ⟨mem_univ _,z⟩⟩)
termination_by (support f).card

end AlgorithmAnalysis.FlowPieces
