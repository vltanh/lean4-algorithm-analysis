module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

/-! Strassen multiplication with one explicit charge per scalar multiplication.
A tower of k two-by-two block rings represents side length 2^k. -/

@[expose] public section
namespace AlgorithmAnalysis.Strassen
inductive Products

abbrev Block (R : Type) := Matrix (Fin 2) (Fin 2) R

variable {R : Type} [Ring R]

def step (mul : R → R → Measured Products R) (a b : Block R) :
    Measured Products (Block R) :=
  let p := mul (a 0 0 + a 1 1) (b 0 0 + b 1 1)
  let q := mul (a 1 0 + a 1 1) (b 0 0)
  let r := mul (a 0 0) (b 0 1 - b 1 1)
  let s := mul (a 1 1) (b 1 0 - b 0 0)
  let t := mul (a 0 0 + a 0 1) (b 1 1)
  let u := mul (a 1 0 - a 0 0) (b 0 0 + b 0 1)
  let v := mul (a 0 1 - a 1 1) (b 1 0 + b 1 1)
  ⟨Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then p.value + s.value - t.value + v.value else r.value + t.value
    else if j = 0 then q.value + s.value else p.value - q.value + r.value + u.value,
   p.cost + q.cost + r.cost + s.cost + t.cost + u.cost + v.cost⟩

theorem lift_exact (mul : R → R → Measured Products R) (c : ℕ)
    (h : ∀ x y, (mul x y).value = x * y ∧ (mul x y).cost = c) (a b : Block R) :
    (step mul a b).value = a * b ∧ (step mul a b).cost = c * 7 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [step, fun x y => (h x y).1, Matrix.mul_apply, Fin.sum_univ_two,
        add_mul, sub_mul, mul_add, mul_sub] <;> abel
  · simp only [step, fun x y => (h x y).2]
    omega

structure Plan where
  scalar : Type
  algebra : Ring scalar
  run : scalar → scalar → Measured Products scalar

attribute [instance] Plan.algebra

def tower (R : Type) [Ring R] : ℕ → Plan
  | 0 => ⟨R, inferInstance, fun a b => .tick Products (a * b)⟩
  | k+1 =>
    let p := tower R k
    ⟨Block p.scalar, inferInstance, step p.run⟩

theorem exact_count (R : Type) [Ring R] (k : ℕ) :
    let p := tower R k
    ∀ x y : p.scalar, (p.run x y).value = x*y ∧ (p.run x y).cost = 7^k := by
  induction k with
  | zero => exact fun _ _ => ⟨rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ]
    exact lift_exact (tower R k).run (7^k) ih

end AlgorithmAnalysis.Strassen
