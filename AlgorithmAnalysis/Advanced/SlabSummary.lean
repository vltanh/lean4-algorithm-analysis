module
public import AlgorithmAnalysis.Advanced.SlabAxis

/-!
# Coverage and multiplicity in an elementary span

An interval stores the minimum depth, the length attaining it and
the sum of all depths. At nonnegative depth the uncovered length is
the weight of depth zero. A uniform increment shifts the minimum
without changing its weight.
-/

@[expose] public section
namespace AlgorithmAnalysis.SlabSweep
open Finset

structure Summary where
  low : ℤ
  weight : ℕ
  total : ℤ
  deriving Repr

namespace Summary

def uniform (l r n : ℤ) : Summary := ⟨n,(r-l).toNat,(r-l)*n⟩

def shift (l r d : ℤ) (s : Summary) : Summary :=
  ⟨s.low + d,s.weight,s.total + (r-l)*d⟩

def atLevel (s : Summary) (k : ℤ) := if s.low = k then s.weight else 0

def join (l m r : ℤ) (s t : Summary) : Summary :=
  if l = m then t
  else if m = r then s
  else
    let k := min s.low t.low
    ⟨k,s.atLevel k + t.atLevel k,s.total+t.total⟩

def covered (l r : ℤ) (s : Summary) := (r-l).toNat - s.atLevel 0

structure Valid (l r : ℤ) (s : Summary) (f : ℤ → ℤ) : Prop where
  lower : ∀ y ∈ Ico l r, s.low ≤ f y
  attained : l < r → ∃ y ∈ Ico l r, f y = s.low
  weight : s.weight = #{y ∈ Ico l r | f y = s.low}
  total : s.total = ∑ y ∈ Ico l r, f y

variable {l m r k : ℤ} {s t : Summary} {f g : ℤ → ℤ}

theorem Valid.congr (h : Valid l r s f) (same : ∀ y ∈ Ico l r, f y = g y) :
    Valid l r s g := by
  constructor
  · intro y my
    rw [← same y my]
    exact h.lower _ my
  · intro lt
    obtain ⟨y,my,eq⟩ := h.attained lt
    exact ⟨y,my,(same _ my).symm.trans eq⟩
  · rw [h.weight,filter_congr (q := fun y => g y = s.low) (fun y my => by rw [same y my])]
  · exact h.total.trans (sum_congr rfl same)

theorem uniform_valid (lr : l ≤ r) (n : ℤ) :
    Valid l r (uniform l r n) (fun _ => n) := by
  refine ⟨fun _ _ => le_rfl,fun lt => ⟨l,mem_Ico.mpr ⟨le_rfl,lt⟩,rfl⟩,?_,?_⟩
  · simp [uniform,Int.card_Ico]
  · rw [sum_const,nsmul_eq_mul,Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.mpr lr)]
    rfl

theorem Valid.shifted (h : Valid l r s f) (lr : l ≤ r) (d : ℤ) :
    Valid l r (shift l r d s) (fun y => f y + d) := by
  constructor
  · exact fun y my => add_le_add_left (h.lower _ my) d
  · intro lt
    obtain ⟨y,my,eq⟩ := h.attained lt
    exact ⟨y,my,congrArg (· + d) eq⟩
  · simpa [shift] using h.weight
  · rw [sum_add_distrib,sum_const,nsmul_eq_mul,Int.card_Ico,
      Int.toNat_of_nonneg (sub_nonneg.mpr lr),← h.total]
    rfl

theorem Valid.level (h : Valid l r s f) (le : k ≤ s.low) :
    s.atLevel k = #{y ∈ Ico l r | f y = k} := by
  rcases le.eq_or_lt with rfl|lt
  · simpa [atLevel] using h.weight
  · rw [atLevel,ite_eq_right lt.ne',eq_comm,card_eq_zero,filter_eq_empty_iff]
    exact fun y my => (lt.trans_le (h.lower y my)).ne'

theorem Valid.joined (left : Valid l m s f) (right : Valid m r t f)
    (lm : l ≤ m) (mr : m ≤ r) : Valid l r (join l m r s t) f := by
  rw [join]
  split
  · subst m; exact right
  split
  · subst m; exact left
  constructor
  · intro y my
    rw [← Ico_union_Ico_eq_Ico lm mr,mem_union] at my
    rcases my with my|my
    · exact (min_le_left _ _).trans (left.lower _ my)
    · exact (min_le_right _ _).trans (right.lower _ my)
  · intro _
    rcases le_total s.low t.low with le|le
    · obtain ⟨y,my,eq⟩ := left.attained (by omega)
      exact ⟨y,mem_Ico.mpr ⟨(mem_Ico.mp my).1,(mem_Ico.mp my).2.trans_le mr⟩,
        eq.trans (min_eq_left le).symm⟩
    · obtain ⟨y,my,eq⟩ := right.attained (by omega)
      exact ⟨y,mem_Ico.mpr ⟨lm.trans (mem_Ico.mp my).1,(mem_Ico.mp my).2⟩,
        eq.trans (min_eq_right le).symm⟩
  · dsimp only
    rw [left.level (min_le_left _ _),right.level (min_le_right _ _),
      ← Ico_union_Ico_eq_Ico lm mr,filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]
  · exact (congrArg₂ (·+·) left.total right.total).trans (sum_split f lm mr)

theorem Valid.positive (h : Valid l r s f) (lr : l ≤ r)
    (nonneg : ∀ y ∈ Ico l r, 0 ≤ f y) :
    covered l r s = #{y ∈ Ico l r | 0 < f y} := by
  rcases lr.eq_or_lt with rfl|lt
  · simp [covered]
  obtain ⟨y,my,eq⟩ := h.attained lt
  have low := (nonneg y my).trans eq.le
  have total := card_filter_add_card_filter_not (s := Ico l r) (fun x => f x = 0)
  have same : {x ∈ Ico l r | f x ≠ 0} = {x ∈ Ico l r | 0 < f x} :=
    filter_congr fun x mx => by have := nonneg x mx; omega
  rw [same,Int.card_Ico] at total
  rw [covered,h.level low]
  omega

end Summary
end AlgorithmAnalysis.SlabSweep
