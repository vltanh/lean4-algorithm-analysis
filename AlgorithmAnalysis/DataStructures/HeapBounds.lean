module
public import AlgorithmAnalysis.Core.Binary
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Array heap path costs in one-based indexing. A sift may stop early
or follow either child. -/

@[expose] public section
namespace AlgorithmAnalysis.HeapPaths
open Finset

inductive Down (n : ℕ) : ℕ → ℕ → Prop
  | stop {i} (h : i ≤ n) : Down n i 0
  | next {i j d} (child : j = 2*i ∨ j = 2*i+1) (tail : Down n j d) : Down n i (d+1)

theorem depth {n i d} (p : Down n i d) : 2^d * i ≤ n := by
  induction p with
  | stop h => simpa
  | next child _ ih =>
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega)).trans ih

theorem budget (n : ℕ) (d : ℕ → ℕ) (valid : ∀ i < n, 2^(d i)*(i+1) ≤ n) :
    (∑ i ∈ range n, d i) + RankCarry.pop n ≤ n := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let m := (n+1)/2
      have lt : m < n+1 := by unfold m; omega
      have lower (i : ℕ) (hi : i < m) : 2^(d i - 1)*(i+1) ≤ m := by
        have v := valid i (by omega)
        cases e : d i with
        | zero => simp; omega
        | succ w =>
          rw [e,pow_succ',mul_assoc] at v
          simp only [Nat.add_sub_cancel]
          unfold m
          omega
      have prev := ih m lt (fun i => d i-1) lower
      have strip : (∑ i ∈ range m, d i) = ∑ i ∈ range (n+1), d i := by
        apply sum_subset (range_mono lt.le)
        intro i hin hout
        rw [mem_range] at hin
        have big : m ≤ i := Nat.le_of_not_gt (fun g => hout (mem_range.mpr g))
        by_contra ne
        have e := (Nat.mul_le_mul_right (i+1)
          (Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ d i by omega))).trans (valid i hin)
        rw [pow_one] at e
        unfold m at big
        omega
      have b := sum_le_sum (s := range m) (f := d) (g := fun i => (d i-1)+1)
        (fun i _ => by omega)
      rw [sum_add_distrib,sum_const,card_range] at b
      simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at b
      rw [← strip, RankCarry.pop]
      unfold m at *
      omega

theorem floyd (n : ℕ) (d : ℕ → ℕ) (valid : ∀ i < n, Down n (i+1) (d i)) :
    (∑ i ∈ range n, d i) ≤ n - RankCarry.pop n :=
  Nat.le_sub_of_add_le (budget n d (fun i h => depth (valid i h)))

end AlgorithmAnalysis.HeapPaths
