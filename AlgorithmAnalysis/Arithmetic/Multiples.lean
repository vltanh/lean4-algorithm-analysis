module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Inclusion and exclusion for intervals of positive integers

At a node of the subset recursion the chosen divisors have least common
multiple `d`. The take branch counts multiples of the next least common
multiple, then removes those counted by a later divisor. Zero divisors
contribute nothing. Divisors may repeat or share factors.
-/

@[expose] public section
namespace AlgorithmAnalysis.Multiples
open Finset Measured

inductive Quotient | floor

def sweep (n : ℕ) : List ℕ → ℕ → Measured Quotient ℕ
  | [], _ => .pure 0
  | x :: xs, d =>
    let m := d.lcm x
    (tick Quotient (n / m)).bind fun all =>
      (sweep n xs d).bind fun skip =>
        (sweep n xs m).map fun both => all + skip - both

def hits (n d : ℕ) (xs : List ℕ) :=
  (Ioc 0 n).filter fun a => d ∣ a ∧ ∃ x ∈ xs, x ∣ a

theorem sweep_spec (n : ℕ) (xs : List ℕ) (d : ℕ) :
    (sweep n xs d).value = #(hits n d xs) ∧ (sweep n xs d).cost + 1 = 2^xs.length := by
  induction xs generalizing d with
  | nil => simp [hits,sweep,Measured.pure]
  | cons x xs ih =>
    obtain ⟨v,c⟩ := ih d
    obtain ⟨w,b⟩ := ih (d.lcm x)
    simp only [sweep,Measured.bind,tick,Measured.map,v,w,List.length_cons,Nat.pow_succ]
    refine ⟨Nat.sub_eq_of_eq_add ?_,by omega⟩
    let s := (Ioc 0 n).filter (d.lcm x ∣ ·)
    have u : s ∪ hits n d xs = hits n d (x :: xs) := by
      ext a
      simp [s,hits,Nat.lcm_dvd_iff]
      tauto
    have i : s ∩ hits n d xs = hits n (d.lcm x) xs := by
      ext a
      simp [s,hits,Nat.lcm_dvd_iff]
      tauto
    rw [← u, ← i, card_union_add_card_inter,Nat.Ioc_filter_dvd_card_eq_div]

/-- Count the positive integers through `n` divisible by some listed divisor. -/
def count (n : ℕ) (xs : List ℕ) := sweep n xs 1

theorem count_spec (n : ℕ) (xs : List ℕ) :
    (count n xs).value = #{a ∈ Ioc 0 n | ∃ x ∈ xs, x ∣ a} ∧
    (count n xs).cost = 2^xs.length - 1 := by
  obtain ⟨v,c⟩ := sweep_spec n xs 1
  exact ⟨by simpa [hits,count] using v,by unfold count; omega⟩

end AlgorithmAnalysis.Multiples
