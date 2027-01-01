module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-! The reservoir stores stream indices. Initially it holds the first k.
At time n choose j uniformly from 0 through n. Swap j with the fresh
index n in the stored set. Thus a draw outside the sample changes nothing.
Histories are counted backwards using the very same involution. -/

@[expose] public section
namespace AlgorithmAnalysis.Reservoir
open Finset

def step (n j : ℕ) (s : Finset ℕ) := s.map (Equiv.swap n j).toEmbedding

@[simp] theorem stored (n j : ℕ) (s : Finset ℕ) : (step n j s).card = s.card :=
  card_map _

theorem reverse_step (n j : ℕ) (s t : Finset ℕ) :
    step n j s = t ↔ s = step n j t := by
  have inv (a : Finset ℕ) : step n j (step n j a) = a := by
    ext x
    simp [step,mem_map_equiv]
  exact ⟨fun e => by rw [← e,inv],fun e => by rw [e,inv]⟩

theorem preimage {n j : ℕ} (hj : j < n+1) (s : Finset ℕ) :
    step n j s ⊆ range n ↔ s ⊆ range (n+1) ∧ j ∉ s := by
  constructor
  · intro h
    have a (i : ℕ) (hi : i ∈ s) : Equiv.swap n j i < n :=
      mem_range.mp (h (mem_map.mpr ⟨i,hi,rfl⟩))
    refine ⟨fun i hi => mem_range.mpr ?_,fun he => ?_⟩
    · specialize a i hi
      rw [Equiv.swap_apply_def] at a
      split at a <;> grind
    · simpa using a j he
  · rintro ⟨h,e⟩ i hi
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hi
    have := mem_range.mp (h hl)
    apply mem_range.mpr
    change Equiv.swap n j l < n
    rw [Equiv.swap_apply_def]
    split <;> grind

def ways (k : ℕ) : ℕ → Finset ℕ → ℕ
  | 0, s => if s = range k then 1 else 0
  | d+1, s => ∑ j ∈ range (k+d+1), ways k d (step (k+d) j s)

theorem uniform (k d : ℕ) (s : Finset ℕ) :
    ways k d s = if s ⊆ range (k+d) ∧ s.card = k then d.factorial else 0 := by
  induction d generalizing s with
  | zero =>
    have iff : s = range k ↔ s ⊆ range k ∧ s.card = k := by
      refine ⟨by rintro rfl; simp,fun h => eq_of_subset_of_card_le h.1 ?_⟩
      simp [h.2]
    simp [ways,iff]
  | succ d ih =>
    rw [ways,← Nat.add_assoc]
    have h (j : ℕ) (hj : j ∈ range (k+d+1)) :
        ways k d (step (k+d) j s) =
          if (s ⊆ range (k+d+1) ∧ s.card = k) ∧ j ∉ s then d.factorial else 0 := by
      simp only [ih,stored,preimage (mem_range.mp hj)]
      split <;> split <;> grind
    rw [sum_congr rfl h]
    by_cases ok : s ⊆ range (k+d+1) ∧ s.card = k
    · simp only [ok,true_and,ite_true,← sum_filter]
      have eq : {j ∈ range (k+d+1) | j ∉ s} = range (k+d+1) \ s := by ext; simp
      rw [eq,sum_const,card_sdiff_of_subset ok.1,ok.2,card_range,Nat.factorial_succ]
      simp [show k+d+1-k=d+1 by omega]
    · simp [ok]

def histories (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => histories k d * (k+d+1)

theorem normalization (k d : ℕ) :
    histories k d = (k+d).choose k * d.factorial := by
  induction d with
  | zero => simp [histories]
  | succ d ih =>
    rw [histories,ih,← Nat.add_assoc,mul_right_comm,Nat.choose_mul_succ_eq,
      show k+d+1-k=d+1 by omega, mul_assoc, Nat.factorial_succ]

theorem probability {k d : ℕ} {s : Finset ℕ} (hs : s ⊆ range (k+d)) (hk : s.card = k) :
    (k+d).choose k * ways k d s = histories k d := by
  rw [uniform,ite_eq_left ⟨hs,hk⟩,normalization]

end AlgorithmAnalysis.Reservoir
