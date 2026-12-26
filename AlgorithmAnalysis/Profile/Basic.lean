module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite profiles of possible outcomes

The order points towards larger observations. `Covered A B` means that every
outcome in A is bounded by one outcome in B, with the same witness used for
all coordinates. Pruning is executable for any decidable partial order.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

def Covered (A B : Finset P) : Prop := ∀ x ∈ A, ∃ y ∈ B, x ≤ y

def Thin (A : Finset P) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

variable {A B C : Finset P}

@[refl] theorem Covered.refl (A : Finset P) : Covered A A := fun x h => ⟨x, h, le_rfl⟩

theorem Covered.trans (h : Covered A B) (g : Covered B C) : Covered A C := by
  intro x hx
  obtain ⟨y, hy, xy⟩ := h x hx
  obtain ⟨z, hz, yz⟩ := g y hy
  exact ⟨z, hz, xy.trans yz⟩

theorem Covered.of_subset (h : A ⊆ B) : Covered A B := fun x hx => ⟨x, h hx, le_rfl⟩

theorem Covered.image [DecidableEq Q] (h : Covered A B) {f : P → Q} (m : Monotone f) :
    Covered (A.image f) (B.image f) := by
  intro _ hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, xy⟩ := h x hx
  exact ⟨_, mem_image_of_mem f hy, m xy⟩

theorem Covered.union [DecidableEq P] {D : Finset P}
    (h : Covered A B) (k : Covered C D) : Covered (A ∪ C) (B ∪ D) := by
  intro x hx
  rcases mem_union.mp hx with l|r
  · obtain ⟨y,hy,le⟩ := h x l
    exact ⟨y, mem_union_left _ hy, le⟩
  · obtain ⟨y,hy,le⟩ := k x r
    exact ⟨y, mem_union_right _ hy, le⟩

/-- Replacing both the inputs and every continuation is sound whenever
the continuation is order preserving in the indicated relation. -/
theorem Covered.bind [DecidableEq Q] {f g : P → Finset Q}
    (h : Covered A B) (cont : ∀ x ∈ A, ∀ y ∈ B, x ≤ y → Covered (f x) (g y)) :
    Covered (A.biUnion f) (B.biUnion g) := by
  intro z hz
  obtain ⟨x,hx,zx⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,le⟩ := h x hx
  obtain ⟨w,hw,zw⟩ := cont x hx y hy le z zx
  exact ⟨w, mem_biUnion.mpr ⟨y,hy,hw⟩, zw⟩

theorem Thin.subset_of_mutual (a : Thin A) (h : Covered A B) (g : Covered B A) : A ⊆ B := by
  intro x hx
  obtain ⟨y, hy, xy⟩ := h x hx
  obtain ⟨z, hz, yz⟩ := g y hy
  have eq := a x hx z hz (xy.trans yz)
  exact (le_antisymm xy (yz.trans_eq eq.symm)).symm ▸ hy

theorem Thin.unique (a : Thin A) (b : Thin B) (h : Covered A B) (g : Covered B A) :
    A = B := Subset.antisymm (a.subset_of_mutual h g) (b.subset_of_mutual g h)

variable [DecidableLE P]

def prune (A : Finset P) := A.filter fun x => ∀ y ∈ A, x ≤ y → y ≤ x

@[simp] theorem mem_prune {x : P} :
    x ∈ prune A ↔ x ∈ A ∧ ∀ y ∈ A, x ≤ y → y ≤ x := mem_filter

theorem prune_sub (A : Finset P) : prune A ⊆ A := filter_subset _ _

theorem prune_thin (A : Finset P) : Thin (prune A) := by
  intro x hx y hy le
  exact le_antisymm le ((mem_prune.mp hx).2 y (prune_sub _ hy) le)

theorem prune_covers (A : Finset P) : Covered A (prune A) := by
  intro x hx
  obtain ⟨y, mem, hi⟩ := exists_maximal (s := A.filter (x ≤ ·))
    ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
  obtain ⟨hy, xy⟩ := mem_filter.mp mem
  refine ⟨y, mem_prune.mpr ⟨hy, ?_⟩, xy⟩
  exact fun z hz yz => hi (mem_filter.mpr ⟨hz,xy.trans yz⟩) yz

theorem prune_le (A : Finset P) : Covered (prune A) A := .of_subset (prune_sub A)

/-- Every summary with exactly the same downward closure contains the frontier. -/
theorem prune_minimal (h : Covered A B) (g : Covered B A) : prune A ⊆ B :=
  (prune_thin A).subset_of_mutual ((prune_le A).trans h) (g.trans (prune_covers A))

theorem prune_eq_iff : prune A = prune B ↔ Covered A B ∧ Covered B A := by
  constructor
  · intro e
    exact ⟨(prune_covers A).trans (e.symm ▸ prune_le B),
      (prune_covers B).trans (e ▸ prune_le A)⟩
  · rintro ⟨h,g⟩
    exact (prune_thin A).unique (prune_thin B)
      (((prune_le A).trans h).trans (prune_covers B))
      (((prune_le B).trans g).trans (prune_covers A))

@[simp] theorem prune_prune (A : Finset P) : prune (prune A) = prune A :=
  prune_eq_iff.mpr ⟨prune_le A, prune_covers A⟩

theorem prune_union [DecidableEq P] (A B : Finset P) :
    prune (prune A ∪ prune B) = prune (A ∪ B) := by
  exact prune_eq_iff.mpr ⟨(prune_le A).union (prune_le B),
    (prune_covers A).union (prune_covers B)⟩

theorem prune_bind [DecidableEq Q] [DecidableLE Q] (A : Finset P) (f : P → Finset Q)
    (mono : ∀ x y, x ≤ y → Covered (f x) (f y)) :
    prune ((prune A).biUnion fun x => prune (f x)) = prune (A.biUnion f) := by
  exact prune_eq_iff.mpr
    ⟨(prune_le A).bind fun x _ y _ le => (prune_le _).trans (mono x y le),
     (prune_covers A).bind fun x _ y _ le => (mono x y le).trans (prune_covers _)⟩

end AlgorithmAnalysis.Profile
