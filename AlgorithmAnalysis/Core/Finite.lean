module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Filtering a finite set

Evaluate a predicate once at every member, retaining the input with the
answer and its charge. The cost is independent of the enumeration order.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
open Finset
variable {α u : Type} [DecidableEq α]

def filterSet (p : α → Measured u Bool) (s : Finset α) : Measured u (Finset α) :=
  let table := s.map ⟨fun x => (x, p x), fun _ _ h => congrArg Prod.fst h⟩
  ⟨(table.filter fun z => z.2.value).image Prod.fst, ∑ z ∈ table, z.2.cost⟩

theorem filterSet_exact (p : α → Measured u Bool) (s : Finset α) :
    filterSet p s = ⟨s.filter (fun x => (p x).value), ∑ x ∈ s, (p x).cost⟩ := by
  rw [filterSet, Measured.mk.injEq]
  constructor
  · ext x
    simp only [mem_image, mem_filter, mem_map]
    constructor
    · rintro ⟨_, ⟨⟨y, hy, rfl⟩, ok⟩, rfl⟩
      exact ⟨hy, ok⟩
    · rintro ⟨hx, ok⟩
      exact ⟨(x,p x), ⟨⟨x,hx,rfl⟩,ok⟩,rfl⟩
  · rw [sum_map]
    rfl

theorem filterSet_uniform (p : α → Measured u Bool) (s : Finset α)
    (test : α → Bool) (c : ℕ) (one : ∀ x, p x = ⟨test x, c⟩) :
    filterSet p s = ⟨s.filter (fun x => test x), s.card * c⟩ := by
  simp [filterSet_exact, one]

end AlgorithmAnalysis.Measured
