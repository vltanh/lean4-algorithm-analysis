module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Multiway cut from minimum isolating cuts. Ties and overlaps
between minimum sides are allowed. The output is a vertex partition. -/

@[expose] public section
namespace AlgorithmAnalysis.Multiway
open Finset
variable {V E : Type} {k : ℕ} [Fintype E]
variable (u v : E → V) (w : E → ℕ) (t : Fin k → V)

def charge {α : Type} [DecidableEq α] (c : V → α) (e : E) :=
  if c (u e) = c (v e) then 0 else w e

def cost {α : Type} [DecidableEq α] (c : V → α) := ∑ e, charge u v w c e

def side (c : V → Fin k) (i : Fin k) (x : V) := decide (c x = i)

theorem twice (c : V → Fin k) :
    ∑ i, cost u v w (side c i) = 2 * cost u v w c := by
  unfold cost
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases eq : c (u e) = c (v e)
  · simp [charge,side,eq]
  · have h (i : Fin k) : charge u v w (side c i) e =
        (if c (u e) = i then w e else 0) + (if c (v e) = i then w e else 0) := by
      by_cases a : c (u e) = i
      · subst i; simp [charge,side,Ne.symm eq]
      by_cases b : c (v e) = i
      · subst i; simp [charge,side,eq]
      simp [charge,side,a,b]
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    simp [charge,eq,two_mul]

variable (s : Fin k → V → Bool) (skip : Fin k)
def active (x : V) := (univ.erase skip).filter fun i => s i x

noncomputable def partition (x : V) :=
  if h : (active s skip x).Nonempty then (active s skip x).min' h else skip

def isolates := ∀ i j, s i (t j) = true ↔ i = j

theorem feasible (ok : isolates t s) (i : Fin k) : partition s skip (t i) = i := by
  unfold partition
  split
  · rename_i h
    exact (ok _ _).mp (mem_filter.mp (min'_mem _ h)).2
  · rename_i h
    by_contra e
    exact h ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩,(ok _ _).mpr rfl⟩⟩

theorem union_bound :
    cost u v w (partition s skip) ≤ ∑ i ∈ univ.erase skip, cost u v w (s i) := by
  unfold cost
  rw [sum_comm (s := univ.erase skip)]
  refine sum_le_sum fun e _ => ?_
  by_cases h : ∃ i ∈ univ.erase skip, s i (u e) ≠ s i (v e)
  · obtain ⟨i,hi,diff⟩ := h
    apply le_trans _ (single_le_sum (f := fun j => charge u v w (s j) e)
      (fun _ _ => Nat.zero_le _) hi)
    simp [charge,diff]; split <;> omega
  · have eq : active s skip (u e) = active s skip (v e) := by
      apply filter_congr
      intro i hi
      rw [show s i (u e) = s i (v e) by by_contra ne; exact h ⟨i,hi,ne⟩]
    have same : partition s skip (u e) = partition s skip (v e) := by
      unfold partition
      simp only [eq]
    simp [charge,same]

theorem ratio (ok : isolates t s)
    (best : ∀ i (b : V → Bool), (∀ j, b (t j) = true ↔ i = j) → cost u v w (s i) ≤ cost u v w b)
    (highest : ∀ i, cost u v w (s i) ≤ cost u v w (s skip))
    (c : V → Fin k) (valid : ∀ i, c (t i) = i) :
    (∀ i, partition s skip (t i) = i) ∧
    k * cost u v w (partition s skip) ≤ (2*k-2) * cost u v w c := by
  refine ⟨feasible t s skip ok,?_⟩
  let f := fun i => cost u v w (s i)
  have b : ∑ i, f i ≤ 2 * cost u v w c := by
    rw [← twice]
    exact sum_le_sum fun i _ => best i (side c i) (fun j => by simp [side,valid,eq_comm])
  have top : ∑ i, f i ≤ k * f skip := by
    simpa [f] using sum_le_sum (s := univ) (fun i _ => highest i)
  have h : (∑ i ∈ univ.erase skip, f i) + f skip = ∑ i, f i :=
    sum_erase_add _ _ (mem_univ skip)
  have p : k * (∑ i ∈ univ.erase skip, f i) ≤ (k-1) * ∑ i, f i := by
    rw [Nat.sub_mul,one_mul,← h,mul_add]
    omega
  apply (Nat.mul_le_mul_left k (union_bound u v w s skip)).trans
  apply p.trans
  have q := Nat.mul_le_mul_left (k-1) b
  rw [← mul_assoc, show (k-1)*2 = 2*k-2 by omega] at q
  exact q

end AlgorithmAnalysis.Multiway
