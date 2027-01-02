module
public import AlgorithmAnalysis.Advanced.RectangleUnion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lebesgue area of the rectangle union

The product of two half-open unit intervals has area one. Taking
coordinate floors assigns each point to exactly one such cell.
Closing the right and top sides only affects a finite union of lines.
-/

@[expose] public section
namespace AlgorithmAnalysis.RectangleUnion
open MeasureTheory

def rectangles (bs : List Box) : Set (ℝ × ℝ) :=
  ⋃ b ∈ bs, Set.Icc (b.left : ℝ) b.right ×ˢ Set.Icc (b.bottom : ℝ) b.top

def halfOpen (bs : List Box) : Set (ℝ × ℝ) :=
  ⋃ b ∈ bs, Set.Ico (b.left : ℝ) b.right ×ˢ Set.Ico (b.bottom : ℝ) b.top

def tile (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (p.1 : ℝ) (p.1+1) ×ˢ Set.Ico (p.2 : ℝ) (p.2+1)

noncomputable def address (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1⌋,⌊p.2⌋)

theorem mem_tile (x : ℝ × ℝ) (p : ℤ × ℤ) : x ∈ tile p ↔ address x = p := by
  cases p
  simp only [tile,address,Set.mem_prod,Set.mem_Ico,Prod.mk.injEq,Int.floor_eq_iff]

theorem mem_halfOpen (bs : List Box) (x : ℝ × ℝ) :
    x ∈ halfOpen bs ↔ address x ∈ cells bs := by
  simp only [halfOpen,cells,address,Set.mem_ofPred_eq,Set.mem_iUnion₂,Set.mem_prod,Set.mem_Ico,
    Box.contains,Int.le_floor,Int.floor_lt,and_assoc,exists_prop]

theorem tiled (bs : List Box) :
    halfOpen bs = ⋃ p ∈ (area_spec bs).1.toFinset, tile p := by
  ext x
  rw [mem_halfOpen,Set.mem_iUnion₂]
  simp [mem_tile]

theorem tile_volume (p : ℤ × ℤ) : volume (tile p) = 1 := by
  change ((volume : Measure ℝ).prod volume) (tile p) = _
  rw [tile,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  simp

theorem halfOpen_volume (bs : List Box) : volume (halfOpen bs) = (area bs).value := by
  have disj : (↑(area_spec bs).1.toFinset : Set (ℤ × ℤ)).PairwiseDisjoint tile := by
    intro p _ q _ ne
    exact Set.disjoint_left.mpr fun x hx hy =>
      ne (((mem_tile x p).mp hx).symm.trans ((mem_tile x q).mp hy))
  rw [tiled,measure_biUnion_finset disj (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)]
  simp [tile_volume,(area_spec bs).2,Set.ncard_eq_toFinset_card _ (area_spec bs).1]

def lines (b : Box) : Set (ℝ × ℝ) :=
  ({(b.right : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(b.top : ℝ)})

theorem lines_null (bs : List Box) : volume (⋃ b ∈ bs, lines b) = 0 := by
  apply (measure_biUnion_null_iff (List.finite_toSet bs).countable).mpr
  intro b _
  change ((volume : Measure ℝ).prod volume) (lines b) = 0
  apply measure_union_null <;> simp [Measure.prod_prod]

theorem volume_eq (bs : List Box) : volume (rectangles bs) = volume (halfOpen bs) := by
  apply le_antisymm
  · rw [← measure_sdiff_null (μ := volume) (s := rectangles bs) (lines_null bs)]
    apply measure_mono
    rintro p ⟨m,away⟩
    obtain ⟨b,mb,⟨l,r⟩,bot,top⟩ := Set.mem_iUnion₂.mp m
    have right : p.1 ≠ (b.right : ℝ) := fun eq =>
      away (Set.mem_iUnion₂.mpr ⟨b,mb,Or.inl ⟨eq,Set.mem_univ _⟩⟩)
    have upper : p.2 ≠ (b.top : ℝ) := fun eq =>
      away (Set.mem_iUnion₂.mpr ⟨b,mb,Or.inr ⟨Set.mem_univ _,eq⟩⟩)
    exact Set.mem_iUnion₂.mpr ⟨b,mb,⟨l,lt_of_le_of_ne r right⟩,bot,lt_of_le_of_ne top upper⟩
  · apply measure_mono
    intro p m
    obtain ⟨b,mb,⟨l,r⟩,bot,top⟩ := Set.mem_iUnion₂.mp m
    exact Set.mem_iUnion₂.mpr ⟨b,mb,⟨l,r.le⟩,bot,top.le⟩

theorem area_volume (bs : List Box) : volume (rectangles bs) = (area bs).value :=
  (volume_eq bs).trans (halfOpen_volume bs)

end AlgorithmAnalysis.RectangleUnion
