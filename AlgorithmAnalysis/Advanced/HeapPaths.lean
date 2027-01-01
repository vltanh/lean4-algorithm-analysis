module
public import AlgorithmAnalysis.Advanced.Amortized
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-! Array heap path costs in one-based indexing. A sift may stop early
or follow either child. Moving up a level costs one parent swap. -/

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
    | zero => simp [RankCarry.pop]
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

/-- With strictly decreasing arrivals in a min-heap, the new key is
smaller than every ancestor and is swapped all the way to the root. -/
def rise (i : ℕ) : ℕ :=
  if i ≤ 1 then 0 else rise (i/2) + 1
termination_by i

theorem log_cost (i : ℕ) : rise i = Nat.log 2 i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [rise]
    split
    · interval_cases i <;> decide
    · rw [ih (i/2) (by omega), Nat.log_div_base]
      have := Nat.le_log_of_pow_le (b := 2) (x := 1) (y := i) (by decide) (by simp; omega)
      omega

theorem insertion (k : ℕ) :
    k * 2^k ≤ ∑ i ∈ range (2^(k+1)), rise (i+1) := by
  rw [pow_succ,mul_two,sum_range_add]
  apply le_add_left
  have h := sum_le_sum (s := range (2^k)) (f := fun _ => k)
    (g := fun i => rise (2^k+i+1)) (fun i _ => by
      rw [log_cost]
      exact Nat.le_log_of_pow_le (by decide) (by omega))
  simpa [mul_comm] using h

end AlgorithmAnalysis.HeapPaths
