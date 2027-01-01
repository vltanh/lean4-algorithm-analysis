module
public import AlgorithmAnalysis.Core.Binary
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Group.Basic

/-!
# Powering in a monoid

The first factor is free. A product costs one multiplication regardless of
its operands. Binary powering uses a square for every digit after the leading
one, and an extra multiplication for each further set bit.
-/

@[expose] public section
namespace AlgorithmAnalysis.Power
open Measured RankCarry
variable {M : Type} [Monoid M]

inductive Product where | multiply

def linear (x : M) : ℕ → Measured Product M
  | 0 => .pure 1
  | 1 => .pure x
  | n + 2 => (linear x (n+1)).bind fun a => tick Product (a*x)

theorem linear_spec (x : M) (n : ℕ) :
    (linear x n).value = x ^ n ∧ (linear x n).cost = n - 1 := by
  match n with
  | 0 => simp [linear, Measured.pure]
  | 1 => simp [linear, Measured.pure]
  | n + 2 =>
    obtain ⟨a, b⟩ := linear_spec x (n+1)
    rw [linear, pow_succ]
    simp only [Measured.bind, tick, a, b]
    exact ⟨trivial, by omega⟩

def binary (x : M) (n : ℕ) : Measured Product M :=
  if n < 2 then .pure (if n = 0 then 1 else x)
  else (binary x (n/2)).bind fun a =>
    (tick Product (a*a)).bind fun b =>
      if n % 2 = 0 then .pure b else tick Product (b*x)
termination_by n
decreasing_by omega

def products (n : ℕ) := Nat.log 2 n + pop n - 1

private theorem pop_one : pop 1 = 1 := by
  rw [pop_step (by decide : 1 ≠ 0), show 1 / 2 = 0 by decide, pop_zero]

theorem products_step {n : ℕ} (h : 2 ≤ n) :
    products n = products (n/2) + 1 + n % 2 := by
  have hz := pop_step (n := n) (by omega)
  have hl := Nat.log_of_one_lt_of_le (by decide : 1 < 2) h
  unfold products
  by_cases he : n / 2 = 1
  · have : pop (n/2) = 1 := by rw [he, pop_one]
    omega
  have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n/2 by omega)
  omega

theorem binary_spec (x : M) (n : ℕ) :
    (binary x n).value = x ^ n ∧ (binary x n).cost = products n := by
  rw [binary]
  split
  next h =>
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl | rfl <;>
      simp [Measured.pure, products, Nat.log_of_lt (show 0 < 2 by decide),
        Nat.log_of_lt (show 1 < 2 by decide), pop_one]
  next h =>
    obtain ⟨a, b⟩ := binary_spec x (n/2)
    rw [products_step (show 2 ≤ n by omega)]
    simp only [Measured.bind, tick, a, b]
    split
    · simp only [Measured.pure, ← pow_add]
      exact ⟨congrArg (x ^ ·) (by omega), by omega⟩
    · simp only [← pow_add, ← pow_succ]
      exact ⟨congrArg (x ^ ·) (by omega), by omega⟩
termination_by n
decreasing_by omega

theorem products_bounds (n : ℕ) :
    products n ≤ 2 * Nat.log 2 n ∧ products n ≤ n - 1 := by
  by_cases h : 2 ≤ n
  · have ⟨logBound, direct⟩ := products_bounds (n / 2)
    rw [products_step h, Nat.log_of_one_lt_of_le (by decide) h]
    omega
  have e : n = 0 ∨ n = 1 := by omega
  rcases e with rfl | rfl <;>
    simp [products, Nat.log_of_lt (show 0 < 2 by decide),
      Nat.log_of_lt (show 1 < 2 by decide), pop_one]
termination_by n
decreasing_by omega

/-- A single set bit requires only squarings. -/
theorem single_bit (k : ℕ) : products (2 ^ k) = k := by
  induction k with
  | zero => simp [products, pop_one, Nat.log_of_lt (show 1 < 2 by decide)]
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, products_step (by omega), show 2^k * 2 / 2 = 2^k by omega, ih]
    omega

/-- With every bit set, every squaring is followed by a multiplication. -/
theorem all_bits (k : ℕ) : products (2 ^ (k+1) - 1) = 2*k := by
  induction k with
  | zero => exact single_bit 0
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hq : 2 ≤ 2 ^ (k+1) := by rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ, products_step (by omega),
      show (2^(k+1) * 2 - 1) / 2 = 2^(k+1) - 1 by omega, ih]
    omega

theorem compare (x : M) (n : ℕ) :
    (binary x n).value = (linear x n).value ∧
    (binary x n).cost ≤ min (2 * Nat.log 2 n) (linear x n).cost := by
  rw [(binary_spec x n).1, (linear_spec x n).1, (binary_spec x n).2, (linear_spec x n).2]
  exact ⟨rfl, le_min (products_bounds n).1 (products_bounds n).2⟩

end AlgorithmAnalysis.Power
