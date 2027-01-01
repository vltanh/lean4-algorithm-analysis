module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith

/-! A shifting scheme for axis-parallel unit squares given by their
lower left corners. Interiors must be disjoint. Coordinates are real,
including negative coordinates. We remove one row and column of unit
cells per period, trying all k simultaneous shifts. -/

@[expose] public section
namespace AlgorithmAnalysis.Shifts
open Finset
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Cell := ℤ × ℤ
def Far (x y : ℝ) := x+1 ≤ y ∨ y+1 ≤ x
def DisjointSquares (p q : Point) := Far p.1 q.1 ∨ Far p.2 q.2
def Packing (s : Finset Point) := ∀ p ∈ s, ∀ q ∈ s, p ≠ q → DisjointSquares p q

variable (k t : ℕ)
def stripe (x : ℝ) : ℤ := (⌊x⌋ - t) % k
def block (x : ℝ) : ℤ := (⌊x⌋ - t) / k
def cell (p : Point) : Cell := (block k t p.1,block k t p.2)
def good (p : Point) : Prop := stripe k t p.1 ≠ 0 ∧ stripe k t p.2 ≠ 0
instance decGood (p : Point) : Decidable (good k t p) := by unfold good; infer_instance

theorem stripes (pos : 0 < k) (x : ℝ) : 0 ≤ stripe k t x ∧ stripe k t x < k ∧
    stripe k t x + k * block k t x = ⌊x⌋ - t := by
  have p : (0:ℤ) < k := by omega
  exact ⟨Int.emod_nonneg _ p.ne',Int.emod_lt_of_pos _ p,Int.emod_add_mul_ediv _ _⟩

theorem apart (pos : 0 < k) {x y : ℝ} (a : stripe k t x ≠ 0) (b : stripe k t y ≠ 0)
    (ne : block k t x ≠ block k t y) : Far x y := by
  obtain ⟨u,v,w⟩ := stripes k t pos x
  obtain ⟨i,j,l⟩ := stripes k t pos y
  have p : (0:ℤ) < k := by omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h := Int.mul_le_mul_of_nonneg_left (show block k t x+1 ≤ block k t y by omega) p.le
    rw [mul_add,mul_one] at h
    have e : (⌊x⌋:ℝ)+2 ≤ ⌊y⌋ := by exact_mod_cast (show ⌊x⌋+2 ≤ ⌊y⌋ by omega)
    exact .inl (by linarith [Int.lt_floor_add_one x,Int.floor_le y])
  · have h := Int.mul_le_mul_of_nonneg_left (show block k t y+1 ≤ block k t x by omega) p.le
    rw [mul_add,mul_one] at h
    have e : (⌊y⌋:ℝ)+2 ≤ ⌊x⌋ := by exact_mod_cast (show ⌊y⌋+2 ≤ ⌊x⌋ by omega)
    exact .inr (by linarith [Int.lt_floor_add_one y,Int.floor_le x])

theorem small (pos : 0 < k) (s : Finset Point) (pack : Packing s) (b : Cell)
    (one : ∀ p ∈ s, cell k t p = b) : s.card ≤ k^2 := by
  let addr := fun p : Point => ((stripe k t p.1).toNat,(stripe k t p.2).toNat)
  rw [pow_two,← card_range k,← card_product]
  apply card_le_card_of_injOn addr
  · intro p _
    have x := stripes k t pos p.1
    have y := stripes k t pos p.2
    simp [addr]; omega
  · intro p hp q hq eq
    have close (x y : ℝ) (u : (stripe k t x).toNat = (stripe k t y).toNat)
        (v : block k t x = block k t y) : ¬Far x y := by
      have e := stripes k t pos x
      have f := stripes k t pos y
      rw [v] at e
      have h : ⌊x⌋ = ⌊y⌋ := by omega
      have l := Int.floor_le x
      have r := Int.lt_floor_add_one x
      rw [h] at l r
      unfold Far
      have := Int.floor_le y
      have := Int.lt_floor_add_one y
      grind
    obtain ⟨e,f⟩ := Prod.mk.inj eq
    obtain ⟨x,y⟩ := Prod.mk.inj ((one p hp).trans (one q hq).symm)
    by_contra ne
    exact (pack p hp q hq ne).elim (close _ _ e x) (close _ _ f y)

theorem once (pos : 0 < k) (x : ℝ) :
    ((range k).filter fun i => stripe k i x = 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_filter,mem_range] at hi hj
  have p : (0:ℤ) < k := by omega
  have e := stripes k i pos x
  have f := stripes k j pos x
  rcases lt_trichotomy (block k i x) (block k j x) with lt|lt|lt
  · have h := Int.mul_le_mul_of_nonneg_left (show block k i x+1 ≤ block k j x by omega) p.le
    rw [mul_add,mul_one] at h; omega
  · rw [lt] at e; omega
  · have h := Int.mul_le_mul_of_nonneg_left (show block k j x+1 ≤ block k i x by omega) p.le
    rw [mul_add,mul_one] at h; omega

def survivors (s : Finset Point) := s.filter (good k t)

theorem average (pos : 0 < k) (s : Finset Point) :
    (k-2)*s.card ≤ ∑ i ∈ range k, (survivors k i s).card := by
  have point (p : Point) : k-2 ≤ ((range k).filter fun i => good k i p).card := by
    have e := card_filter_add_card_filter_not (s := range k) (fun i => good k i p)
    have sub : (range k).filter (fun i => ¬good k i p) ⊆
        (range k).filter (fun i => stripe k i p.1 = 0) ∪
        (range k).filter (fun i => stripe k i p.2 = 0) := by
      intro i hi
      obtain ⟨m,r⟩ := mem_filter.mp hi
      unfold good at r
      rw [mem_union,mem_filter,mem_filter]
      grind
    have a := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at e
    have := once k pos p.1
    have := once k pos p.2
    omega
  rw [mul_comm,← smul_eq_mul,← sum_const]
  refine (sum_le_sum fun p _ => point p).trans ?_
  simp only [survivors,card_filter]
  rw [sum_comm]


def choices (s : Finset Point) :=
  (range (k^2+1)).biUnion fun j => s.powersetCard j

theorem candidates (s : Finset Point) :
    (choices k s).card ≤ (k^2+1)*(s.card+1)^(k^2) := by
  have b (j : ℕ) (hj : j ∈ range (k^2+1)) : (s.powersetCard j).card ≤
      (s.card+1)^(k^2) := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : s.card ≤ s.card+1) j).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))))
  exact card_biUnion_le.trans ((sum_le_sum b).trans (by simp))

theorem local_best (s : Finset Point) :
    ∃ u ∈ choices k s, Packing u ∧ u ⊆ s ∧
      ∀ z ⊆ s, Packing z → z.card ≤ k^2 → z.card ≤ u.card := by
  classical
  let a := (choices k s).filter Packing
  have mem (z : Finset Point) (h : z ⊆ s) (ok : Packing z) (lim : z.card ≤ k^2) :
      z ∈ a := mem_filter.mpr ⟨mem_biUnion.mpr ⟨z.card,mem_range.mpr (by omega),
        mem_powersetCard.mpr ⟨h,rfl⟩⟩,ok⟩
  obtain ⟨u,m,opt⟩ := exists_max_image a Finset.card
    ⟨∅,mem _ (empty_subset _) (by simp [Packing]) (by simp)⟩
  obtain ⟨c,p⟩ := mem_filter.mp m
  obtain ⟨j,_,e⟩ := mem_biUnion.mp c
  exact ⟨u,c,p,(mem_powersetCard.mp e).1,fun z hs ok l => opt z (mem z hs ok l)⟩

def part (s : Finset Point) (b : Cell) := s.filter fun x => cell k t x = b

theorem fixed (pos : 0 < k) (s : Finset Point) :
    ∃ u ⊆ survivors k t s, Packing u ∧
      ∀ z ⊆ s, Packing z → (survivors k t z).card ≤ u.card := by
  let w := survivors k t s
  let cells := w.image (cell k t)
  choose localSet mem ok sub best using fun b => local_best k (part k t w b)
  let u := cells.biUnion localSet
  have point (x : Point) (hx : x ∈ u) :
      x ∈ w ∧ x ∈ localSet (cell k t x) := by
    obtain ⟨b,m,h⟩ := mem_biUnion.mp hx
    obtain ⟨a,e⟩ := mem_filter.mp (sub b h)
    exact ⟨a,by rw [e]; exact h⟩
  refine ⟨u,fun x hx => (point x hx).1,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨a,c⟩ := point x hx
    obtain ⟨b,d⟩ := point y hy
    by_cases eq : cell k t x = cell k t y
    · rw [eq] at c
      exact ok _ x c y d ne
    have e := (mem_filter.mp a).2
    have f := (mem_filter.mp b).2
    by_cases g : block k t x.1 = block k t y.1
    · exact .inr (apart k t pos e.2 f.2 (fun h => eq (Prod.ext g h)))
    · exact .inl (apart k t pos e.1 f.1 g)
  · intro z zs pack
    have holds : survivors k t z ⊆ w := by
      intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨zs m,e⟩
    have dis : (↑cells : Set Cell).PairwiseDisjoint localSet := by
      intro a ha b hb ne
      apply disjoint_left.mpr
      intro x hx hy
      exact ne (((mem_filter.mp (sub a hx)).2).symm.trans (mem_filter.mp (sub b hy)).2)
    have mass : ∑ b ∈ cells, (part k t (survivors k t z) b).card = (survivors k t z).card := by
      unfold part
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
        (fun x hx => mem_image_of_mem (cell k t) (holds hx))]
    rw [← mass,show u = cells.biUnion localSet from rfl,card_biUnion dis]
    refine sum_le_sum fun b _ => ?_
    let r := part k t (survivors k t z) b
    have inc : r ⊆ z := (filter_subset _ _).trans (filter_subset _ _)
    have valid : Packing r := fun x hx y hy e => pack x (inc hx) y (inc hy) e
    exact best b r (fun x hx => mem_filter.mpr
      ⟨holds (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩) valid
      (small k t pos r valid b (fun x hx => (mem_filter.mp hx).2))

/-- The chosen shift depends on the input and local optima only.
The same output dominates the stated fraction of every packing. -/
theorem approximation (pos : 0 < k) (s : Finset Point) :
    ∃ t ∈ range k, ∃ u ⊆ survivors k t s, Packing u ∧
      ∀ z ⊆ s, Packing z → (k-2)*z.card ≤ k*u.card := by
  choose u sub ok h using fun t => fixed k t pos s
  obtain ⟨t,m,best⟩ := exists_max_image (range k) (fun t => (u t).card)
    ⟨0,mem_range.mpr pos⟩
  refine ⟨t,m,u t,sub t,ok t,?_⟩
  intro z hz p
  have b := sum_le_sum (s := range k) fun j hj => (h j z hz p).trans (best j hj)
  exact (average k pos z).trans (by simpa using b)

end
end AlgorithmAnalysis.Shifts
