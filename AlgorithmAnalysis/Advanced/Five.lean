module
public import AlgorithmAnalysis.Advanced.NutsBolts

/-! Selection with disjoint groups of five, ignoring up to four keys in
the pivot selection only. Small instances and individual groups use all
unordered pair comparisons. A partition tests each nonpivot key once.
Inputs are sets of distinct keys, with zero-based requested ranks. -/

@[expose] public section
namespace AlgorithmAnalysis.Five
open Finset

abbrev Keys := Finset ℕ
def left (s : Keys) (p : ℕ) := s.filter fun x => x < p
def right (s : Keys) (p : ℕ) := s.filter fun x => p < x
def Ranked (s : Keys) (k p : ℕ) := p ∈ s ∧ (left s p).card = k

theorem rank (s : Keys) (k : ℕ) (hk : k < s.card) : ∃ p, Ranked s k p := by
  obtain ⟨r,h⟩ := NutsBolts.ranks id Function.injective_id s (s.card-1) (by omega)
  obtain ⟨x,e⟩ := r.surjective ⟨k,by omega⟩
  exact ⟨x,x.property,((h x).1.symm.trans (congrArg Fin.val e))⟩

theorem partition {s : Keys} {p : ℕ} (h : p ∈ s) :
    (left s p).card + (right s p).card + 1 = s.card :=
  NutsBolts.sizes id Function.injective_id h

inductive Batch : Keys → Keys → Prop
  | rest {s} (last : s.card < 5) : Batch s ∅
  | add {s g m : Keys} {p : ℕ} (sub : g ⊆ s) (size : g.card = 5)
      (mid : Ranked g 2 p) (tail : Batch (s \ g) m) : Batch s (insert p m)

theorem group (s : Keys) : ∃ m, Batch s m := by
  by_cases small : s.card < 5
  · exact ⟨_,.rest small⟩
  obtain ⟨g,sub,sz⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  obtain ⟨p,hp⟩ := rank g 2 (by omega)
  have := card_sdiff_add_card_eq_card sub
  obtain ⟨m,h⟩ := group (s \ g)
  exact ⟨_,.add sub sz hp h⟩
termination_by s.card
decreasing_by omega

theorem groups {s m : Keys} (h : Batch s m) :
    m ⊆ s ∧ 5*m.card ≤ s.card ∧ s.card ≤ 5*m.card+4 := by
  induction h with
  | rest last => simp; omega
  | @add s g m p sub size mid tail ih =>
    have hs : m ⊆ s := ih.1.trans sdiff_subset
    have no : p ∉ m := fun e => (mem_sdiff.mp (ih.1 e)).2 mid.1
    have := card_sdiff_add_card_eq_card sub
    rw [card_insert_of_notMem no]
    exact ⟨insert_subset (sub mid.1) hs,by omega,by omega⟩

/-- A threshold predicate holding on a group median holds on at least
three keys. This transfer is used once for each direction. -/
theorem charge {s m : Keys} (h : Batch s m) (P : ℕ → Prop) [DecidablePred P]
    (support : ∀ g p, g.card = 5 → Ranked g 2 p → P p → 3 ≤ (g.filter P).card) :
    3*(m.filter P).card ≤ (s.filter P).card := by
  induction h with
  | rest => simp
  | @add s g m p sub size mid tail ih =>
    have no : p ∉ m := fun e => (mem_sdiff.mp ((groups tail).1 e)).2 mid.1
    have d : Disjoint (g.filter P) ((s \ g).filter P) :=
      disjoint_sdiff.mono (filter_subset _ _) (filter_subset _ _)
    have eq : (s.filter P).card = (g.filter P).card + ((s \ g).filter P).card := by
      rw [← card_union_of_disjoint d,← filter_union,union_sdiff_of_subset sub]
    rw [eq,filter_insert]
    split
    · rename_i good
      rw [card_insert_of_notMem (by simp [no])]
      have := support g p size mid good
      omega
    · omega

theorem complement (s : Keys) (p : ℕ) :
    (s.filter (· ≤ p)).card + (right s p).card = s.card ∧
    (s.filter (p ≤ ·)).card + (left s p).card = s.card := by
  constructor
  · simpa [right] using card_filter_add_card_filter_not (s := s) (· ≤ p)
  · simpa [left] using card_filter_add_card_filter_not (s := s) (p ≤ ·)

theorem discard {s m : Keys} {p : ℕ} (h : Batch s m)
    (mid : Ranked m (m.card/2) p) :
    3*((m.card+1)/2) + (right s p).card ≤ s.card ∧
    3*((m.card+1)/2) + (left s p).card ≤ s.card := by
  have a := partition mid.1
  have b := mid.2
  obtain ⟨c,d⟩ := complement m p
  obtain ⟨e,f⟩ := complement s p
  constructor
  · have z := charge h (· ≤ p) (by
      intro g q sz r le
      have u := partition r.1
      have v := r.2
      have w := (complement g q).1
      have mon : g.filter (· ≤ q) ⊆ g.filter (· ≤ p) := by
        intro i hi; simp at hi ⊢; grind
      have := card_le_card mon
      omega)
    omega
  · have z := charge h (p ≤ ·) (by
      intro g q sz r le
      have v := r.2
      have w := (complement g q).2
      have mon : g.filter (q ≤ ·) ⊆ g.filter (p ≤ ·) := by
        intro i hi; simp at hi ⊢; grind
      have := card_le_card mon
      omega)
    omega


def work (s m : Keys) := 10*m.card + (s.card-1)

inductive Run : Keys → ℕ → ℕ → ℕ → Prop
  | small {s : Keys} {k x} (stop : s.card ≤ 60) (ans : Ranked s k x) :
      Run s k x (s.card*(s.card-1)/2)
  | hit {s m : Keys} {k p a} (large : 60 < s.card) (groups : Batch s m)
      (pivot : Run m (m.card/2) p a) (eq : (left s p).card = k) :
      Run s k p (work s m+a)
  | low {s m : Keys} {k p a x b} (large : 60 < s.card) (groups : Batch s m)
      (pivot : Run m (m.card/2) p a) (less : k < (left s p).card)
      (tail : Run (left s p) k x b) : Run s k x (work s m+a+b)
  | high {s m : Keys} {k p a x b} (large : 60 < s.card) (groups : Batch s m)
      (pivot : Run m (m.card/2) p a) (more : (left s p).card < k)
      (tail : Run (right s p) (k-(left s p).card-1) x b) : Run s k x (work s m+a+b)

theorem budget {s m : Keys} {a b t : ℕ} (h : Batch s m)
    (med : a+3 ≤ 30*m.card) (sub : b+3 ≤ 30*t)
    (cut : 3*((m.card+1)/2)+t ≤ s.card) :
    work s m+a+b+3 ≤ 30*s.card := by
  have g := groups h
  unfold work
  omega

theorem lift_left {s : Keys} {p k x : ℕ} (h : Ranked (left s p) k x) : Ranked s k x := by
  obtain ⟨m,e⟩ := h
  obtain ⟨hx,lt⟩ := mem_filter.mp m
  have eq : left (left s p) x = left s x := by
    ext i; simp [left]; grind
  exact ⟨hx,eq ▸ e⟩

theorem lift_right {s : Keys} {p k x : ℕ} (hp : p ∈ s) (more : (left s p).card < k)
    (h : Ranked (right s p) (k-(left s p).card-1) x) : Ranked s k x := by
  obtain ⟨m,e⟩ := h
  obtain ⟨hx,lt⟩ := mem_filter.mp m
  have eq : right (right s p) x = right s x := by
    ext i; simp [right]; grind
  have a := partition hp
  have b := partition hx
  have c := partition m
  rw [eq] at c
  exact ⟨hx,by omega⟩

theorem verified {s : Keys} {k x c : ℕ} (r : Run s k x c) :
    Ranked s k x ∧ c+3 ≤ 30*s.card := by
  induction r with
  | @small s k x stop ans =>
    have pos := card_pos.mpr (show s.Nonempty from ⟨x,ans.1⟩)
    refine ⟨ans,?_⟩
    have b : s.card*(s.card-1) ≤ 60*s.card-6 := by
      by_cases low : s.card < 6
      · have := Nat.mul_le_mul_left s.card (show s.card-1 ≤ 5 by omega)
        omega
      · have := Nat.mul_le_mul_left s.card (show s.card-1 ≤ 59 by omega)
        omega
    omega
  | hit large g pivot eq ih =>
    have a := groups g
    exact ⟨⟨a.1 ih.1.1,eq⟩,by unfold work; omega⟩
  | low _ g _ _ _ i j =>
    exact ⟨lift_left j.1,budget g i.2 j.2 (discard g i.1).2⟩
  | high _ g _ more _ i j =>
    exact ⟨lift_right ((groups g).1 i.1.1) more j.1,
      budget g i.2 j.2 (discard g i.1).1⟩

theorem terminate (s : Keys) (k : ℕ) (hk : k < s.card) : ∃ x c, Run s k x c := by
  by_cases stop : s.card ≤ 60
  · obtain ⟨x,h⟩ := rank s k hk
    exact ⟨_,_,.small stop h⟩
  obtain ⟨m,h⟩ := group s
  have g := groups h
  obtain ⟨p,a,r⟩ := terminate m (m.card/2) (by omega)
  have mid := (verified r).1
  have sz := partition (g.1 mid.1)
  rcases lt_trichotomy k (left s p).card with l|l|l
  · obtain ⟨x,b,q⟩ := terminate (left s p) k l
    exact ⟨_,_,.low (by omega) h r l q⟩
  · exact ⟨_,_,.hit (by omega) h r l.symm⟩
  · obtain ⟨x,b,q⟩ := terminate (right s p) (k-(left s p).card-1) (by omega)
    exact ⟨_,_,.high (by omega) h r l q⟩
termination_by s.card
decreasing_by all_goals omega

end AlgorithmAnalysis.Five
