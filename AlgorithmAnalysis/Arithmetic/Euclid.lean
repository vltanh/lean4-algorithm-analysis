module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log

/-!
# Euclid's algorithm

A step counts the remainder, including the last zero remainder. The second
argument controls the bound even if the inputs arrive in increasing order.
Consecutive Fibonacci numbers attain the lower threshold for that argument.
-/

@[expose] public section
namespace AlgorithmAnalysis.Euclid
open Nat

inductive Division where | remainder

def compute (a b : ℕ) : Measured Division ℕ :=
  if h : b = 0 then .pure a
  else
    let rest := compute b (a % b)
    ⟨rest.value, 1 + rest.cost⟩
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

@[simp] theorem stop (a : ℕ) : compute a 0 = ⟨a, 0⟩ := by
  rw [compute, dite_eq_left rfl]
  rfl

theorem step {a b : ℕ} (h : 0 < b) :
    compute a b = ⟨(compute b (a % b)).value, 1 + (compute b (a % b)).cost⟩ := by
  rw [compute, dite_eq_right (ne_of_gt h)]

theorem value (a b : ℕ) : (compute a b).value = a.gcd b := by
  by_cases h : b = 0
  · simp [h]
  rw [step (Nat.pos_of_ne_zero h), gcd_comm a b, gcd_rec b a, gcd_comm (a % b)]
  exact value b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- A run of length `k` needs a second argument of at least `F(k+1)`. An
ordered pair with unequal entries needs a first argument of at least `F(k+2)`. -/
theorem threshold (a b : ℕ) (pos : 0 < b) :
    fib ((compute a b).cost + 1) ≤ b ∧
    (b < a → fib ((compute a b).cost + 2) ≤ a) := by
  rw [step pos]
  dsimp only
  by_cases hr : a % b = 0
  · rw [hr, stop]
    simp only [show 1 + 0 + 1 = 2 by rfl, show 1 + 0 + 2 = 3 by rfl, fib_two,
      show fib 3 = 2 by decide]
    omega
  have ⟨small, large⟩ := threshold b (a % b) (Nat.pos_of_ne_zero hr)
  have hb := large (Nat.mod_lt a pos)
  rw [Nat.add_comm 1]
  refine ⟨hb, ?_⟩
  intro h
  have hle : a % b ≤ a - b := by
    rw [Nat.mod_eq_sub_mod h.le]
    exact Nat.mod_le _ _
  rw [fib_add_two]
  exact (Nat.add_le_add small hb).trans (by omega)
termination_by b
decreasing_by exact Nat.mod_lt _ pos

theorem fib_growth (k : ℕ) : 2 ^ (k / 2) ≤ fib (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ, fib_add_two]
    have := fib_le_fib_succ (n := n + 1)
    omega

theorem compute_spec (a b : ℕ) :
    (compute a b).Ensures (2 * Nat.log 2 b + 1) (· = a.gcd b) := by
  refine ⟨?_, value a b⟩
  by_cases h : b = 0
  · simp [h]
  have bound := (threshold a b (Nat.pos_of_ne_zero h)).1
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) ((fib_growth _).trans bound)
  omega

theorem consecutive (k : ℕ) :
    (compute (fib (k + 3)) (fib (k + 2))).cost = k + 1 := by
  induction k with
  | zero =>
    rw [step (fib_pos.mpr (by decide)), show fib (0 + 2) = 1 by decide]
    simp [Nat.mod_one]
  | succ k ih =>
    have lt : fib (k + 2) < fib (k + 3) := fib_lt_fib_succ (by omega)
    have hr : fib (k + 4) % fib (k + 3) = fib (k + 2) := by
      rw [fib_add_two (n := k + 2), Nat.add_mod_right, Nat.mod_eq_of_lt lt]
    rw [step (fib_pos.mpr (by omega)), hr]
    dsimp only
    rw [ih, Nat.add_comm 1]

/-- Exact worst-case threshold with an upper limit on the second input. -/
theorem worst_case (k limit : ℕ) :
    (∃ a b, b ≤ limit ∧ k + 1 ≤ (compute a b).cost) ↔ fib (k + 2) ≤ limit := by
  constructor
  · rintro ⟨a, b, le, h⟩
    have pos : 0 < b := by
      by_contra! hz
      simp [show b = 0 by omega] at h
    exact (fib_mono (Nat.succ_le_succ h)).trans ((threshold a b pos).1.trans le)
  · intro h
    exact ⟨_, _, h, (consecutive k).ge⟩

end AlgorithmAnalysis.Euclid
