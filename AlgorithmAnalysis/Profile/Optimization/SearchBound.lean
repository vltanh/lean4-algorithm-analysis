module
public import AlgorithmAnalysis.Profile.Optimization.Partition
public import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Counting search nodes modulo relabeling

The first empty label is the only possible new label. With `j` labels
occupied there are at most `j` ways to continue with an existing label
and one way to increase the number occupied. Summing this recurrence by
depth gives the sum of truncated Bell numbers. The leaf test succeeds
unconditionally, so at most one leaf is charged.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Partition
open Finset Blocks
variable {d k r : ℕ}

def hit {α : Type} : Option α → ℕ
  | none => 0
  | some _ => 1

private theorem first_bound {α β : Type} (l : List α)
    (f : α → Measured Permute.Test (Option β)) (p : α → ℕ)
    (h : ∀ a, (f a).cost ≤ p a + hit (f a).value) :
    (Permute.first f l).cost ≤ (l.map p).sum + hit (Permute.first f l).value := by
  induction l with
  | nil => simp [Permute.first,Measured.pure]
  | cons a l ih =>
    have e := h a
    cases v : (f a).value <;>
      simp [Permute.first,Measured.bind,v,Measured.pure,hit] at e ih ⊢ <;> omega

/-- All candidates are charged, including labels rejected by the symmetry test. -/
def attempts (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, n+1 => k + j * attempts k j n + if j < k then attempts k (j+1) n else 0

def occupied (s : State d k) := univ.filter fun i => (s i).points ≠ []

def fresh (s : State d k) := univ.filter fun i => (s i).points = [] ∧ Available s i

theorem fresh_bound (s : State d k) :
    (fresh s).card ≤ if (occupied s).card < k then 1 else 0 := by
  split
  · refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨ei,ai⟩ := (mem_filter.mp hi).2
    obtain ⟨ej,aj⟩ := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with h | h | h
    · exact ((aj.resolve_left (not_not.mpr ej)) i h ei).elim
    · exact h
    · exact ((ai.resolve_left (not_not.mpr ei)) j h ej).elim
  · rename_i full
    have eq := eq_of_subset_of_card_le (subset_univ (occupied s)) (by simpa using le_of_not_gt full)
    apply le_of_eq
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (mem_filter.mp (show i ∈ occupied s from eq.symm ▸ mem_univ i)).2
      (mem_filter.mp hi).2.1

theorem occupied_put (s : State d k) (i : Fin k) (x : V d) :
    occupied (put s i x) = insert i (occupied s) := by
  ext j
  rw [occupied,mem_filter]
  by_cases e : j = i
  · subst j
    simp [occupied,put,Row.push]
  · simp [occupied,put,e]

private def priceOf (s : State d k) (n : ℕ) (i : Fin k) :=
  1 + (if i ∈ occupied s then attempts k (occupied s).card n else 0) +
    (if i ∈ fresh s then attempts k ((occupied s).card+1) n else 0)

private theorem prices (s : State d k) (n : ℕ) :
    ((List.finRange k).map (priceOf s n)).sum ≤ attempts k (occupied s).card (n+1) := by
  have eq := List.sum_toFinset (priceOf s n) (List.nodup_finRange k)
  rw [← eq,List.toFinset_finRange,attempts]
  unfold priceOf
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp
  have le := Nat.mul_le_mul_right (attempts k ((occupied s).card+1) n) (fresh_bound s)
  simpa only [ite_mul,one_mul,zero_mul] using le

theorem run_bound (r : ℕ) (xs : List (V d)) (s : State d k) :
    let z := (rule r).run xs s
    z.cost ≤ attempts k (occupied s).card xs.length + hit z.value := by
  induction xs generalizing s with
  | nil => simp [Assign.Rule.run,rule,attempts,hit]
  | cons x xs ih =>
    let f (i : Fin k) : Measured Permute.Test (Option (State d k)) :=
      (Measured.mk (trial r x i s) 1).bind fun z =>
        match z with
        | none => .pure none
        | some t => (rule r).run xs t
    have cost (i : Fin k) : (f i).cost ≤ priceOf s xs.length i + hit (f i).value := by
      cases e : trial r x i s with
      | none => simp [f,e,Measured.bind,Measured.pure,hit,priceOf]; omega
      | some t =>
        obtain ⟨⟨ok,_,_⟩,rfl⟩ := trial_iff.mp e
        have z := ih (put s i x)
        rw [occupied_put] at z
        by_cases mem : i ∈ occupied s
        · rw [insert_eq_of_mem mem] at z
          simp only [f,e,Measured.bind,priceOf,ite_eq_left mem]
          omega
        · rw [card_insert_of_notMem mem] at z
          have available : i ∈ fresh s :=
            mem_filter.mpr ⟨mem_univ _,by simpa [occupied] using mem,ok⟩
          simp only [f,e,Measured.bind,priceOf,ite_eq_right mem,ite_eq_left available]
          omega
    have eq : (rule r).run (x::xs) s = Permute.first f (List.finRange k) := by
      rw [Assign.Rule.run]
      congr 1
      funext i
      dsimp [f,Measured.bind,rule]
      cases trial r x i s <;> rfl
    rw [eq]
    exact (first_bound (List.finRange k) f _ cost).trans
      (Nat.add_le_add_right (prices s xs.length) _)

/-- Set partitions with up to `k` blocks. -/
def partitions (k n : ℕ) := ∑ j ∈ range (k+1), Nat.stirlingSecond n j

private def weighted (k i n : ℕ) :=
  ∑ j ∈ range (k+1), Nat.stirlingSecond i j * attempts k j n

private theorem shift (k i n : ℕ) :
    (∑ j ∈ range (k+1), Nat.stirlingSecond i j *
      (j * attempts k j n + if j < k then attempts k (j+1) n else 0)) =
      weighted k (i+1) n := by
  unfold weighted
  simp only [Nat.mul_add,sum_add_distrib]
  have left :
      (∑ j ∈ range (k+1), Nat.stirlingSecond i j *
          (if j < k then attempts k (j+1) n else 0)) =
        ∑ j ∈ range k, Nat.stirlingSecond i j * attempts k (j+1) n := by
    rw [sum_range_succ]
    simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.mp hj)]
  rw [left,sum_range_succ',sum_range_succ' (fun j => Nat.stirlingSecond (i+1) j * _)]
  simp only [Nat.stirlingSecond_succ_zero,zero_mul,mul_zero,add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.stirlingSecond_succ_succ,Nat.add_mul ((j+1)*_) _,
    Nat.mul_comm (j+1) (Nat.stirlingSecond i (j+1)),Nat.mul_assoc]

private theorem weighted_step (k i n : ℕ) :
    weighted k i (n+1) = k * partitions k i + weighted k (i+1) n := by
  unfold weighted
  simp only [attempts, Nat.add_assoc k _ _]
  rw [show (∑ j ∈ range (k+1), Nat.stirlingSecond (i+1) j * attempts k j n)
        = _ from (shift k i n).symm]
  unfold partitions
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.mul_add,Nat.mul_comm _ k]

theorem attempts_eq (k n : ℕ) :
    attempts k 0 n = k * ∑ i ∈ range n, partitions k i := by
  have total (n i : ℕ) :
      weighted k i n = k * ∑ j ∈ range n, partitions k (i+j) := by
    induction n generalizing i with
    | zero => simp [weighted,attempts]
    | succ n ih =>
      rw [weighted_step,ih,sum_range_succ',Nat.mul_add]
      simp only [Nat.add_zero,Nat.add_right_comm i 1,Nat.add_assoc]
      exact Nat.add_comm ..
  have zero : weighted k 0 n = attempts k 0 n := by
    unfold weighted
    rw [sum_range_succ']
    simp
  simpa [zero] using total n 0

def bound (k n : ℕ) :=
  min (Assign.budget k n) (1 + k * ∑ i ∈ range n, partitions k i)

theorem bound_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) : bound a n ≤ bound b n := by
  apply min_le_min (Assign.budget_mono h _)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul h
  apply sum_le_sum
  intro i _
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

theorem solve_bound (b : V d) (r k : ℕ) :
    (solve b r k).cost ≤ bound k (∏ i, (b i + 1)) := by
  refine le_min (solve_spec b r k).1 ?_
  have h := run_bound r (order b) (fun _ : Fin k => Row.empty)
  have zero : occupied (fun _ : Fin k => Row.empty (d := d)) = ∅ := by
    ext
    simp [occupied,Row.empty]
  dsimp only at h
  rw [zero,card_empty,(order_spec b).2.2.2,attempts_eq] at h
  have e {α : Type} (o : Option α) : hit o ≤ 1 := by cases o <;> simp [hit]
  rw [Nat.add_comm]
  exact h.trans (Nat.add_le_add_left (e _) _)

theorem finite_search (b : V d) (r k : ℕ) :
    let n := ∏ i, (b i + 1)
    let z := solve b r k
    z.cost ≤ bound k n ∧
    (∀ C, z.value = some C → Certificate b r C) ∧
    (z.value = none ↔ ¬Supports (box b) (Limited b r) k) ∧
    (k = 1 → Assign.budget k n = n+1) ∧
    (2 ≤ k → k^n ≤ Assign.budget k n ∧ Assign.budget k n + 2 ≤ 3 * k^n) := by
  have h := (solve_spec b r k).2
  exact ⟨solve_bound b r k,h.1,h.2,fun e => e.symm ▸ Assign.budget_one _,
    Assign.budget_bound _ _⟩

end AlgorithmAnalysis.Profile.Partition
