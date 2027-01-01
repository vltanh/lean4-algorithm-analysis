module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Jaccard similarity from one common uniform permutation. -/

@[expose] public section
namespace AlgorithmAnalysis.MinHash
open Finset
variable {K : Type} [LinearOrder K] [Fintype K]

def wins (s : Finset K) (p : Equiv.Perm K) (x : K) :=
  x ∈ s ∧ ∀ y ∈ s, p x ≤ p y

omit [Fintype K] in
theorem unique {s : Finset K} {p : Equiv.Perm K} {x y : K}
    (hx : wins s p x) (hy : wins s p y) : x = y :=
  p.injective (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

open scoped Classical
noncomputable def weight (s : Finset K) (x : K) : ℕ :=
  ∑ p : Equiv.Perm K, if wins s p x then 1 else 0

omit [Fintype K] in
theorem swap_mem {s : Finset K} {a b : K} (ha : a ∈ s) (hb : b ∈ s)
    (x : K) (hx : x ∈ s) : Equiv.swap a b x ∈ s := by
  by_cases u : x = a
  · simpa [u] using hb
  by_cases v : x = b
  · simpa [v] using ha
  rwa [Equiv.swap_apply_of_ne_of_ne u v]

theorem exchange {s : Finset K} {a b : K} (ha : a ∈ s) (hb : b ∈ s) :
    weight s a = weight s b := by
  let e : Equiv.Perm K ≃ Equiv.Perm K := Equiv.equivCongr (Equiv.swap a b) (Equiv.refl K)
  unfold weight
  apply Fintype.sum_equiv e
  intro p
  have eq (x : K) : e p x = p (Equiv.swap a b x) := rfl
  have h : wins s p a ↔ wins s (e p) b := by
    constructor
    · intro u
      refine ⟨hb,fun x hx => ?_⟩
      rw [eq,eq,Equiv.swap_apply_right]
      exact u.2 _ (swap_mem ha hb x hx)
    · intro u
      refine ⟨ha,fun x hx => ?_⟩
      have := u.2 _ (swap_mem ha hb x hx)
      simpa [eq] using this
  simp [h]

def collision (s t : Finset K) (p : Equiv.Perm K) :=
  ∃ x, wins s p x ∧ wins t p x

omit [Fintype K] in
theorem joint (s t : Finset K) (p : Equiv.Perm K) :
    collision s t p ↔ ∃ x ∈ s ∩ t, wins (s ∪ t) p x := by
  constructor
  · rintro ⟨x,u,v⟩
    refine ⟨x,mem_inter.mpr ⟨u.1,v.1⟩,mem_union_left _ u.1,fun y hy => ?_⟩
    exact (mem_union.mp hy).elim (u.2 y) (v.2 y)
  · rintro ⟨x,h,u⟩
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact ⟨x,⟨a,fun y hy => u.2 y (mem_union_left _ hy)⟩,
      ⟨b,fun y hy => u.2 y (mem_union_right _ hy)⟩⟩

theorem mass (s u : Finset K) (a : K) (ha : a ∈ s) (sub : u ⊆ s) :
    (∑ p : Equiv.Perm K, if ∃ x ∈ u, wins s p x then 1 else 0) =
      u.card * weight s a := by
  have one (p : Equiv.Perm K) :
      (if ∃ x ∈ u, wins s p x then 1 else 0) =
      ∑ x ∈ u, if wins s p x then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨x,hx,w⟩ := h
      rw [sum_eq_single_of_mem x hx (fun y _ ne => ite_eq_right (fun h => ne (unique h w))),
        ite_eq_left w]
    · rename_i h
      exact (sum_eq_zero fun x hx => ite_eq_right (fun w => h ⟨x,hx,w⟩)).symm
  simp only [one]
  rw [sum_comm]
  exact sum_const_nat fun x hx => exchange (sub hx) ha

theorem jaccard (s t : Finset K) (hs : s.Nonempty) :
    (∑ p : Equiv.Perm K, if collision s t p then 1 else 0) * (s ∪ t).card =
    (s ∩ t).card * Fintype.card (Equiv.Perm K) := by
  obtain ⟨a,ha⟩ := hs
  have hu : a ∈ s ∪ t := mem_union_left _ ha
  have h := mass (s ∪ t) (s ∪ t) a hu (by exact fun _ x => x)
  have all (p : Equiv.Perm K) : ∃ x ∈ s ∪ t, wins (s ∪ t) p x := by
    obtain ⟨x,hx,w⟩ := exists_min_image (s ∪ t) p ⟨a,hu⟩
    exact ⟨x,hx,hx,w⟩
  simp only [all,ite_true] at h
  simp at h
  simp only [joint]
  rw [mass _ _ a hu (fun _ hx => mem_union_left _ (mem_inter.mp hx).1),
      mul_assoc,mul_comm (weight _ _),← h]

end AlgorithmAnalysis.MinHash
