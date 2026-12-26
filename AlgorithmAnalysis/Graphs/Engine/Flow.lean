module
public import AlgorithmAnalysis.Graphs.Engine.Program

@[expose] public section
/-! Cut calculus on flat arc arrays. Equal opposite total capacities
suffice. There is no need to pair individual parallel copies. -/
namespace SW
open Engine Finset Function
open scoped Classical
noncomputable section

abbrev Side := ℕ → Prop
structure Graph where
  n : ℕ
  m : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ
  wt : ℕ → ℝ
  valid : ∀ i < m, src i < n ∧ dst i < n
  pos : ∀ i < m, 0 ≤ wt i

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
end SW
