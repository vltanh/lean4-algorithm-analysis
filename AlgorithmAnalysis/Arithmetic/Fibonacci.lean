module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log

/-!
# Fibonacci numbers by fast doubling

The state at index `k` is the pair of consecutive numbers beginning at `k`.
A new binary digit requires the product for the even member and both
squares for the odd member. Doubling by addition is free in this count.
-/
@[expose] public section
namespace AlgorithmAnalysis.Fibonacci
open Measured Nat

inductive Product where | multiply

def double (p : ℕ × ℕ) (odd : Bool) : Measured Product (ℕ × ℕ) := do
  let (a,b) := p
  let c ← tick Product (a * (b + b - a))
  let x ← tick Product (b * b)
  let y ← tick Product (a * a)
  let d := x + y
  Measured.pure (if odd then (d,c+d) else (c,d))

theorem double_spec (k : ℕ) (odd : Bool) :
    let z := double (fib k, fib (k+1)) odd
    z.value = (fib (2*k + odd.toNat), fib (2*k + odd.toNat + 1)) ∧ z.cost = 3 := by
  have even := fib_two_mul k
  have next := fib_two_mul_add_one k
  rw [two_mul (fib _)] at even
  simp only [sq] at next
  cases odd <;> simp [double, tick, Measured.pure, fib_add_two, even, next]

def pair (n : ℕ) : Measured Product (ℕ × ℕ) :=
  if n < 2 then .pure (n,1)
  else (pair (n/2)).bind (double · (decide (n%2 = 1)))
termination_by n
decreasing_by omega

theorem pair_spec (n : ℕ) :
    (pair n).value = (fib n, fib (n+1)) ∧ (pair n).cost = 3 * Nat.log 2 n := by
  rw [pair]
  split
  next h =>
    rw [Nat.log_of_lt h]
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [Measured.pure]
  next h =>
    have ⟨v, c⟩ := pair_spec (n/2)
    have ⟨w, d⟩ := double_spec (n/2) (decide (n%2 = 1))
    have eq : 2 * (n / 2) + (decide (n%2 = 1)).toNat = n := by
      by_cases odd : n%2 = 1 <;> simp [odd] <;> omega
    simp only [Measured.bind, v, c, w, d, eq]
    rw [Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ n by omega)]
    exact ⟨trivial, by omega⟩
termination_by n
decreasing_by omega

def fast (n : ℕ) := (pair n).map Prod.fst

theorem fast_spec (n : ℕ) :
    (fast n).value = fib n ∧ (fast n).cost = 3 * Nat.log 2 n := by
  simp [fast, Measured.map, (pair_spec n).1, (pair_spec n).2]

end AlgorithmAnalysis.Fibonacci
