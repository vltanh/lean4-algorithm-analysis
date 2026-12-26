module
public import AlgorithmAnalysis.Graphs.Matching.Certificates

/-!
# First-fit coloring and maximal independent sets

Process vertices from right to left. The least available color is at most the
number of distinct neighbors already processed. The vertices assigned zero
form an independent dominating set.
-/

@[expose] public section

namespace AlgorithmAnalysis.Coloring
open Finset Matching
variable {n : ℕ}

def neighbors (g : Graph n) (x : Fin n) : SetV n :=
  univ.filter fun y => x ≠ y ∧ (g x y = true ∨ g y x = true)

theorem adjacent {g : Graph n} {x y : Fin n} :
    y ∈ neighbors g x ↔ x ∈ neighbors g y := by
  simp [neighbors, ne_comm, or_comm]

def available (s : Finset ℕ) := range (s.card + 1) \ s

theorem exists_free (s : Finset ℕ) : (available s).Nonempty := by
  by_contra h
  have e := card_le_card (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h) :
    range (s.card + 1) ⊆ s)
  simp at e

def first (s : Finset ℕ) := (available s).min' (exists_free s)

theorem first_spec (s : Finset ℕ) :
    first s ∉ s ∧ first s ≤ s.card ∧ (first s ≠ 0 → 0 ∈ s) := by
  obtain ⟨l, h⟩ := mem_sdiff.mp (min'_mem (available s) (exists_free s))
  refine ⟨h, Nat.le_of_lt_succ (mem_range.mp l), fun ne => ?_⟩
  by_contra z
  exact ne (Nat.eq_zero_of_le_zero (min'_le _ _ (by simp [available, z])))

def paint (g : Graph n) : List (Fin n) → Fin n → ℕ
  | [] => fun _ => 0
  | x :: xs =>
    let c := paint g xs
    let used := ((neighbors g x ∩ xs.toFinset).image c)
    Function.update c x (first used)

def firstFit (g : Graph n) := paint g (List.finRange n)

def independent (g : Graph n) : SetV n := univ.filter fun x => firstFit g x = 0

theorem paint_spec (g : Graph n) (l : List (Fin n)) (hl : l.Nodup) :
    ∀ x ∈ l, paint g l x ≤ (neighbors g x).card ∧
      (∀ y ∈ l, y ∈ neighbors g x → paint g l x ≠ paint g l y) ∧
      (paint g l x ≠ 0 → ∃ y ∈ l, y ∈ neighbors g x ∧ paint g l y = 0) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hl
    let c := paint g l
    let seen := neighbors g v ∩ l.toFinset
    have keep (x) (h : x ∈ l) : paint g (v :: l) x = c x :=
      Function.update_of_ne (show x ≠ v by rintro rfl; contradiction) _ _
    have here : paint g (v :: l) v = first (seen.image c) := Function.update_self ..
    obtain ⟨free, bound, zero⟩ := first_spec (seen.image c)
    have diff (y) (hy : y ∈ l) (e : y ∈ neighbors g v) :
        paint g (v :: l) v ≠ paint g (v :: l) y := by
      rw [here, keep y hy]
      exact fun h => free (h.symm ▸ mem_image_of_mem c (show y ∈ seen from
        mem_inter.mpr ⟨e, List.mem_toFinset.mpr hy⟩))
    intro x hx₀
    rcases List.mem_cons.mp hx₀ with rfl | hx
    · refine ⟨here.le.trans (bound.trans (card_image_le.trans
        (card_le_card inter_subset_left))), ?_, ?_⟩
      · intro y hy e
        rcases List.mem_cons.mp hy with rfl | h
        · simp [neighbors] at e
        exact diff y h e
      · rw [here]
        intro nz
        obtain ⟨y, hy, cy⟩ := mem_image.mp (zero nz)
        obtain ⟨a, b⟩ := mem_inter.mp hy
        have yl := List.mem_toFinset.mp b
        exact ⟨y, List.mem_cons_of_mem _ yl, a, (keep y yl).trans cy⟩
    · obtain ⟨b, a, z⟩ := ih nd x hx
      refine ⟨(keep x hx).le.trans b, ?_, ?_⟩
      · intro y hy e
        rcases List.mem_cons.mp hy with rfl | h
        · exact (diff x hx (adjacent.mp e)).symm
        rw [keep x hx, keep y h]
        exact a y h e
      · rw [keep x hx]
        intro nz
        obtain ⟨y, hy, e, w⟩ := z nz
        exact ⟨y, List.mem_cons_of_mem _ hy, e, (keep y hy).trans w⟩

theorem firstFit_spec (g : Graph n) (x : Fin n) :
    firstFit g x ≤ (neighbors g x).card ∧
      ∀ y ∈ neighbors g x, firstFit g x ≠ firstFit g y := by
  have h := paint_spec g _ (List.nodup_finRange n) x (by simp)
  exact ⟨h.1, fun y => h.2.1 y (by simp)⟩

/-- Independence and maximality, including isolated vertices. -/
theorem independent_spec (g : Graph n) :
    (∀ x ∈ independent g, ∀ y ∈ independent g, y ∉ neighbors g x) ∧
      (∀ x ∉ independent g, ∃ y ∈ independent g, y ∈ neighbors g x) := by
  simp only [independent, mem_filter, mem_univ, true_and]
  refine ⟨fun x hx y hy e => (firstFit_spec g x).2 y e (hx.trans hy.symm), ?_⟩
  intro x hx₀
  obtain ⟨y, _, e, z⟩ := (paint_spec g _ (List.nodup_finRange n) x (by simp)).2.2 hx₀
  exact ⟨y, z, e⟩

inductive Test | neighbor

/-- Materialize the neighbor predicate once per candidate and vertex. -/
def measuredPaint (g : Graph n) : List (Fin n) → Measured Test (Fin n → ℕ)
  | [] => .pure (fun _ => 0)
  | x::xs => (measuredPaint g xs).bind fun c =>
    (Measured.materialize Test (fun y : Fin n =>
      decide (x ≠ y ∧ (g x y = true ∨ g y x = true)))).map fun adjacent =>
        let used := (((univ.filter fun y => adjacent y) ∩ xs.toFinset).image c)
        Function.update c x (first used)

theorem measuredPaint_exact (g : Graph n) (l : List (Fin n)) :
    measuredPaint g l = ⟨paint g l, l.length * n⟩ := by
  induction l with
  | nil => simp [measuredPaint, Measured.pure, paint]
  | cons x xs ih =>
    simp [measuredPaint, ih, Measured.bind, Measured.map, Measured.materialize_exact,
      paint, neighbors, Nat.succ_mul]

def measuredFirstFit (g : Graph n) := measuredPaint g (List.finRange n)

theorem measuredFirstFit_exact (g : Graph n) :
    measuredFirstFit g = ⟨firstFit g, n^2⟩ := by
  simp [measuredFirstFit, measuredPaint_exact, firstFit, pow_two]

theorem measuredIndependent_exact (g : Graph n) :
    (measuredFirstFit g).map (fun c => univ.filter (fun x => c x = 0)) =
      ⟨independent g, n^2⟩ := by
  rw [measuredFirstFit_exact]
  rfl

end AlgorithmAnalysis.Coloring
