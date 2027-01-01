module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Graham's list scheduling bound, including arbitrary tie breaking. -/

@[expose] public section
namespace AlgorithmAnalysis.ListSchedule
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Jobs are stored in reverse chronological order. -/
def load : List (ι × ℕ) → ι → ℕ
  | [], _ => 0
  | (i,p)::xs, j => load xs j + if j = i then p else 0

theorem total (xs : List (ι × ℕ)) :
    ∑ j, load xs j = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [load]
  | cons x xs ih =>
    rcases x with ⟨i,p⟩
    simp [load, sum_add_distrib, ih, add_comm]

omit [Fintype ι] in
theorem job_le (xs : List (ι × ℕ)) (t : ℕ) (h : ∀ i, load xs i ≤ t) :
    ∀ p ∈ xs.map Prod.snd, p ≤ t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨i,p⟩
    simp only [List.map_cons, List.mem_cons]
    intro j hj
    rcases hj with rfl | hj
    · have := h i
      simp [load] at this
      omega
    · exact ih (fun k => (Nat.le_add_right _ _).trans (h k)) j hj

variable (pick : (ι → ℕ) → ι)

def assign : List ℕ → List (ι × ℕ)
  | [] => []
  | p::ps =>
    let xs := assign ps
    (pick (load xs),p)::xs

omit [Fintype ι] in
theorem jobs (ps : List ℕ) : (assign pick ps).map Prod.snd = ps := by
  induction ps <;> simp_all [assign]

variable (least : ∀ (l : ι → ℕ) i, l (pick l) ≤ l i)

include least in
theorem guarantee (ps : List ℕ) (t : ℕ) (fits : ∀ p ∈ ps, p ≤ t) (j : ι) :
    Fintype.card ι * load (assign pick ps) j ≤ ps.sum + (Fintype.card ι - 1)*t := by
  induction ps with
  | nil => simp [assign,load]
  | cons p ps ih =>
    specialize ih (fun x h => fits x (by simp [h]))
    let l := load (assign pick ps)
    have pos : 0 < Fintype.card ι := @Fintype.card_pos ι _ ⟨j⟩
    have avg : Fintype.card ι * l (pick l) ≤ ps.sum := by
      have h := sum_le_sum (s := univ) fun i _ => least l i
      simpa [l, total, jobs] using h
    simp only [assign, load, List.sum_cons]
    split
    · rename_i e
      rw [e, mul_add]
      have hp := Nat.mul_le_mul_left (Fintype.card ι-1) (fits p (by simp))
      rw [Nat.sub_mul, one_mul] at hp
      unfold l at avg
      omega
    · rw [add_zero]; omega

/- Compare against any feasible assignment with the same multiset of jobs. -/
include least in
theorem ratio (ps : List ℕ) (alt : List (ι × ℕ)) (perm : (alt.map Prod.snd).Perm ps)
    (t : ℕ) (cap : ∀ i, load alt i ≤ t) (j : ι) :
    Fintype.card ι * load (assign pick ps) j ≤ (2*Fintype.card ι-1)*t := by
  have fits : ∀ p ∈ ps, p ≤ t :=
    fun p h => job_le alt t cap p (perm.mem_iff.mpr h)
  have h := guarantee pick least ps t fits j
  have b := sum_le_sum (s := univ) fun i _ => cap i
  rw [total, perm.sum_eq, sum_const, card_univ] at b
  change ps.sum ≤ Fintype.card ι * t at b
  have pos : 0 < Fintype.card ι := @Fintype.card_pos ι _ ⟨j⟩
  rw [show 2*Fintype.card ι - 1 = Fintype.card ι + (Fintype.card ι - 1) by omega, add_mul]
  omega

end AlgorithmAnalysis.ListSchedule
