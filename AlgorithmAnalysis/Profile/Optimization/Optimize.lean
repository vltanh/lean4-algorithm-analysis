module
public import AlgorithmAnalysis.Profile.Optimization.SearchBound
public import AlgorithmAnalysis.Core.Parametric
public import AlgorithmAnalysis.Profile.Prices.Range

/-!
# Optimizing the size or ceiling of a price family

Both searches are exact. The outer count is the number of decisions, the
inner count is the sum of search tests. Neither includes the arithmetic
used to prepare a box or check a proposed extension.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Partition
open Blocks Finset Boundary
variable {d k r : ℕ} {b : V d}

abbrev volume (b : V d) := ∏ i, (b i + 1)

theorem minimum_width (h : Supports (box b) (Limited b r) k) : (middle b).card ≤ k := by
  obtain ⟨_,lim,ok⟩ := h
  exact (box_width b k).mp (ok.width fun i => (lim i).1)

theorem mono {l t : ℕ} (h : Supports (box b) (Limited b r) k) (size : k ≤ l) (top : r ≤ t) :
    Supports (box b) (Limited b t) l := by
  obtain ⟨C,ok,all⟩ := (limited_iff b r k).mp h
  let D (i : Fin l) := if hi : i.val < k then C ⟨i.val,hi⟩ else []
  refine (limited_iff ..).mpr ⟨D,?_,?_⟩
  · intro i
    unfold D
    split
    · rename_i h
      obtain ⟨ordered,inside,bound⟩ := ok ⟨i.val,h⟩
      exact ⟨ordered,inside,bound.trans top⟩
    · simp [rates,fee]
  · intro x hx
    obtain ⟨i,hi,u⟩ := all x hx
    refine ⟨i.castLE size,by simpa [D] using hi,?_⟩
    intro j hj
    unfold D at hj
    split at hj
    · rename_i h
      exact Fin.ext (congrArg (Fin.val (n := k)) (u ⟨j.val,h⟩ hj))
    · contradiction

theorem target_bound (le : total b ≤ r) :
    Supports (box b) (Limited b r) (targets b).card := by
  obtain ⟨F,caps,ok⟩ := (single_count b _).mpr le_rfl
  refine ⟨F,?_,ok⟩
  intro i
  obtain ⟨x,e⟩ := caps i
  rw [e]
  exact ⟨cap_mono _,cap_diminishing _,(sum_le_sum (fun j _ => min_le_right _ _)).trans le⟩

def feasible (b : V d) (r k : ℕ) : Measured Permute.Test Bool :=
  if total b ≤ r ∧ (middle b).card ≤ k then (solve b r k).map Option.isSome
  else .pure false

theorem feasible_spec (b : V d) (r k : ℕ) :
    (feasible b r k).cost ≤ bound k (volume b) ∧
    ((feasible b r k).value = true ↔ Supports (box b) (Limited b r) k) := by
  unfold feasible
  split
  · have a := finite_search b r k
    exact ⟨a.1,by simp only [Measured.map,Option.isSome_iff_ne_none,ne_eq,a.2.2.1,not_not]⟩
  · rename_i h
    exact ⟨Nat.zero_le _,⟨fun p => by contradiction,
      fun p => (h ⟨top_bound p,minimum_width p⟩).elim⟩⟩

def ceiling (b : V d) (k : ℕ) : Joint (Meter Permute.Test) (Option ℕ) :=
  if (middle b).card ≤ k then
    (priced (fun r => feasible b r k) 0 (2 ^ total b - 1)).map some
  else .pure none

def count (b : V d) (r : ℕ) : Joint (Meter Permute.Test) (Option ℕ) :=
  if total b ≤ r then
    (priced (feasible b r) 0 (targets b).card).map some
  else .pure none

theorem ceiling_spec (b : V d) (k : ℕ) :
    let z := ceiling b k
    (z.value = none ↔ k < (middle b).card) ∧
    (∀ r, Supports (box b) (Limited b r) k ↔ ∃ a, z.value = some a ∧ a ≤ r) ∧
    z.cost .calls ≤ total b ∧ z.cost .work ≤ z.cost .calls * bound k (volume b) := by
  unfold ceiling
  split
  · rename_i le
    obtain ⟨eq,c,w⟩ := minimum (fun r => feasible b r k)
      (fun r => Supports (box b) (Limited b r) k)
      (fun i => (feasible_spec b i k).2)
      (fun _ _ h p => mono p le_rfl h) _ _ ((limited_width b k).mpr le)
      (fun r _ => (feasible_spec b r k).1)
    have lt : 0 < 2 ^ total b := Nat.pow_pos (by decide)
    refine ⟨by simp [Joint.map,le],fun r => ?_,c.trans ?_,w⟩
    · simp [Joint.map,eq]
    · exact Nat.clog_le_of_le_pow (by omega)
  · rename_i no
    refine ⟨iff_of_true rfl (lt_of_not_ge no),fun r => ?_,Nat.zero_le _,Nat.zero_le _⟩
    have h : ¬ Supports (box b) (Limited b r) k := fun p => no (minimum_width p)
    simp [Joint.pure,h]

theorem count_spec (b : V d) (r : ℕ) :
    let z := count b r
    (z.value = none ↔ r < total b) ∧
    (∀ k, Supports (box b) (Limited b r) k ↔ ∃ a, z.value = some a ∧ a ≤ k) ∧
    z.cost .calls ≤ Nat.clog 2 ((targets b).card + 1) ∧
    z.cost .work ≤ z.cost .calls * bound ((targets b).card - 1) (volume b) := by
  unfold count
  split
  · rename_i le
    obtain ⟨eq,c,w⟩ := minimum (feasible b r)
      (fun k => Supports (box b) (Limited b r) k) (fun k => (feasible_spec b r k).2)
      (fun _ _ h p => mono p h le_rfl) _ (bound ((targets b).card - 1) (volume b))
      (target_bound le)
      (fun i hi => (feasible_spec b r i).1.trans (bound_mono (Nat.le_pred_of_lt hi) _))
    exact ⟨by simp [Joint.map,le],fun k => by simp [Joint.map,eq],c,w⟩
  · rename_i no
    refine ⟨iff_of_true rfl (lt_of_not_ge no),fun k => ?_,Nat.zero_le _,Nat.zero_le _⟩
    have h : ¬ Supports (box b) (Limited b r) k := fun p => no (top_bound p)
    simp [Joint.pure,h]

end AlgorithmAnalysis.Profile.Partition
