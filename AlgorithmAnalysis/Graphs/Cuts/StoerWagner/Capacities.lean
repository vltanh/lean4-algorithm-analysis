module
public import AlgorithmAnalysis.Graphs.PriorityScan.Program
public import AlgorithmAnalysis.Graphs.PriorityScan.FlatArcs

@[expose] public section
/-! Cut calculus on flat arc arrays. Equal opposite total capacities
suffice. There is no need to pair individual parallel copies. -/
namespace AlgorithmAnalysis.FlatArcs
open Engine Finset Function
open scoped Classical
noncomputable section

namespace Graph
variable (G : Graph)
def flow (P Q : Side) := ∑ i ∈ range G.m, if P (G.src i) ∧ Q (G.dst i) then G.wt i else 0
def Symmetric := ∀ P Q, G.flow P Q = G.flow Q P
def cut (c : Side) := G.flow (fun u => ¬c u) c
def row (x y : ℕ) := G.flow (· = x) (· = y)
def key (X : Finset ℕ) (y : ℕ) := G.flow (· ∉ X) (· = y)
def paid (X : Finset ℕ) (c : Side) := G.flow (fun u => u ∉ X ∧ ¬c u) (fun u => u ∉ X ∧ c u)
def inc (X : Finset ℕ) (c : Side) (y : ℕ) := G.flow (fun u => u ∉ X ∧ c u ≠ c y) (· = y)
def Split (c : Side) := ∃ x < G.n, ∃ y < G.n, c x ≠ c y

theorem congrFlow {P Q P' Q' : Side} (p : ∀ x < G.n, P x ↔ P' x)
    (q : ∀ x < G.n, Q x ↔ Q' x) : G.flow P Q = G.flow P' Q' := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨u,v⟩ := G.valid i (mem_range.mp hi)
  simp only [p _ u,q _ v]

theorem nonneg (P Q : Side) : 0 ≤ G.flow P Q := by
  apply sum_nonneg
  intro i hi
  split
  · exact G.pos _ (mem_range.mp hi)
  · exact le_rfl

theorem plus {P Q A B : Side} (e : ∀ u, P u ↔ A u ∨ B u)
    (disj : ∀ u, A u → ¬B u) : G.flow P Q = G.flow A Q + G.flow B Q := by
  unfold flow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : A (G.src i)
  · simp [e,h,disj _ h]
  · simp [e,h]

variable {X : Finset ℕ} {x y : ℕ}
theorem key_step (hx : x ∈ X) (y : ℕ) : G.key (X.erase x) y = G.key X y + G.row x y := by
  apply G.plus
  · intro u; by_cases hu : u = x <;> simp [hu]
  · exact fun _ hu h => hu (h.symm ▸ hx)

theorem key_initial (y : ℕ) : G.key (range G.n) y = 0 := by
  unfold key flow
  apply sum_eq_zero
  intro i hi
  simp [(G.valid _ (mem_range.mp hi)).1]

theorem inc_step (hx : x ∈ X) (c : Side) (diff : c x ≠ c y) :
    G.inc (X.erase x) c y = G.inc X c y + G.row x y := by
  apply G.plus
  · intro u; by_cases hu : u = x <;> simp [hu,diff,hx]
  · exact fun _ hu h => hu.1 (h.symm ▸ hx)

theorem paid_step (sym : G.Symmetric) (hx : x ∈ X) (c : Side) :
    G.paid (X.erase x) c = G.paid X c + G.inc X c x := by
  unfold paid inc
  by_cases cx : c x
  · rw [sym, sym (fun u => u ∉ X ∧ ¬c u) (fun u => u ∉ X ∧ c u),
      sym (fun u => u ∉ X ∧ c u ≠ c x) (· = x)]
    have e : (fun u => u ∉ X.erase x ∧ ¬c u) = (fun u => u ∉ X ∧ ¬c u) := by
      funext u; by_cases h : u = x <;> simp [h,cx]
    rw [e]
    simp only [cx,ne_eq,eq_iff_iff,iff_true]
    apply G.plus
    · intro u; by_cases h : u = x <;> simp [h,cx]
    · exact fun _ hu h => hu.1 (h.symm ▸ hx)
  · have e : (fun u => u ∉ X.erase x ∧ c u) = (fun u => u ∉ X ∧ c u) := by
      funext u; by_cases h : u = x <;> simp [h,cx]
    rw [e, sym (fun u => u ∉ X ∧ c u ≠ c x) (· = x)]
    simp only [cx,ne_eq,eq_iff_iff,iff_false,not_not]
    apply G.plus
    · intro u; by_cases h : u = x <;> simp [h,cx]
    · exact fun _ hu h => hu.1 (h.symm ▸ hx)

theorem dominates (sym : G.Symmetric) (hx : x ∈ X) (hy : y ∈ X.erase x)
    (best : G.key X y ≤ G.key X x) (c : Side) (a : ℕ)
    (ih : ∀ z ∈ X, c a ≠ c z → G.key X z ≤ G.paid X c + G.inc X c z)
    (ne : c x ≠ c y) :
    G.key (X.erase x) y ≤ G.paid (X.erase x) c + G.inc (X.erase x) c y := by
  rw [G.key_step hx, G.inc_step hx c ne, ← add_assoc]
  apply add_le_add_left
  by_cases h : c a = c x
  · exact (ih _ (mem_of_mem_erase hy) (h ▸ ne : c a ≠ c y)).trans <|
      add_le_add_left (by rw [G.paid_step sym hx]; exact le_add_of_nonneg_right (G.nonneg _ _)) _
  · rw [G.paid_step sym hx]
    exact best.trans ((ih x hx h).trans (le_add_of_nonneg_right (G.nonneg _ _)))

end Graph
end
end AlgorithmAnalysis.FlatArcs

namespace AlgorithmAnalysis.FlatArcs.Graph
open Finset
open scoped Classical
noncomputable section
variable (G : Graph)

theorem flow_rows (P Q : Side) :
    G.flow P Q =
      ∑ x ∈ range G.n, ∑ y ∈ range G.n, if P x ∧ Q y then G.row x y else 0 := by
  have unfoldRow (x y : ℕ) : (if P x ∧ Q y then G.row x y else 0) =
      ∑ i ∈ range G.m, if G.src i = x then
        (if G.dst i = y then (if P x ∧ Q y then G.wt i else 0) else 0) else 0 := by
    split
    case isTrue h =>
      unfold row flow
      apply sum_congr rfl
      intro i _
      by_cases a : G.src i = x <;> simp [a]
    case isFalse h => simp
  simp_rw [unfoldRow]
  have swapSum (x : ℕ) := sum_comm (s := range G.n) (t := range G.m)
    (f := fun y i => if G.src i = x then
      (if G.dst i = y then (if P x ∧ Q y then G.wt i else 0) else 0) else 0)
  simp_rw [swapSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := G.valid i (mem_range.mp hi)
  rw [sum_eq_single_of_mem (G.src i) (mem_range.mpr a)]
  · simp [b]
  · intro x _ ne
    simp [Ne.symm ne]

theorem symmetric_iff : G.Symmetric ↔ ∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x := by
  refine ⟨fun h x _ y _ => h (· = x) (· = y),fun h P Q => ?_⟩
  rw [flow_rows,flow_rows, sum_comm (s := range G.n) (t := range G.n)]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  simp only [h x (mem_range.mp hx) y (mem_range.mp hy),and_comm]
end
end AlgorithmAnalysis.FlatArcs.Graph
