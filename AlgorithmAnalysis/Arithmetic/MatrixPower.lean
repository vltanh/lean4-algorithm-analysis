module
public import AlgorithmAnalysis.Arithmetic.Power
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Powers over a semiring

Each dense product stores its entries before the next squaring. Count
one scalar multiplication per term in a dot product. The walk theorem
keeps the factors in traversal order, even over a noncommutative semiring.
-/

@[expose] public section
namespace AlgorithmAnalysis.MatrixPower
open Matrix Finset Measured
variable {R : Type} [Semiring R] {n : ℕ}

abbrev Square (R : Type) (n : ℕ) := Matrix (Fin n) (Fin n) R

@[ext] structure Stored (R : Type) (n : ℕ) where
  matrix : Square R n

/-- Freeze a row and then the array of rows. -/
def store (A : Square R n) : Stored R n :=
  ⟨.of (cache (fun i => cache (fun j => A i j)))⟩

omit [Semiring R] in
@[simp] theorem stored (A : Square R n) : (store A).matrix = A := by
  ext i j
  simp [store]

instance : One (Stored R n) := ⟨⟨1⟩⟩
instance : Mul (Stored R n) := ⟨fun a b => store (a.matrix * b.matrix)⟩

@[simp] theorem one_matrix : (1 : Stored R n).matrix = 1 := rfl

@[simp] theorem mul_matrix (a b : Stored R n) : (a*b).matrix = a.matrix * b.matrix :=
  stored _

instance : Monoid (Stored R n) where
  mul_assoc a b c := Stored.ext (by simp [mul_assoc])
  one_mul a := Stored.ext (by simp)
  mul_one a := Stored.ext (by simp)

def forget : Stored R n →* Square R n where
  toFun := Stored.matrix
  map_one' := rfl
  map_mul' := mul_matrix

inductive Scalar | multiply

def power (A : Square R n) (k : ℕ) :=
  ((Power.binary (store A) k).reprice Scalar (n^3)).map Stored.matrix

theorem power_spec (A : Square R n) (k : ℕ) :
    (power A k).value = A^k ∧ (power A k).cost = n^3 * Power.products k := by
  obtain ⟨v,c⟩ := Power.binary_spec (store A) k
  simp only [power,Measured.map,reprice,v,c]
  exact ⟨(map_pow forget (store A) k).trans (by simp [forget]),trivial⟩

/-- A length-`k` walk is specified by its initial vertex and the `k`
successive destinations. Its contribution vanishes at the wrong endpoint. -/
def weight (A : Square R n) (t : Fin n) :
    (k : ℕ) → Fin n → (Fin k → Fin n) → R
  | 0, s, _ => if s = t then 1 else 0
  | k+1, s, w => A s (w 0) * weight A t k (w 0) (Fin.tail w)

theorem walks (A : Square R n) (s t : Fin n) (k : ℕ) :
    (power A k).value s t = ∑ w : Fin k → Fin n, weight A t k s w := by
  rw [(power_spec _ _).1]
  induction k generalizing s with
  | zero => simp [weight,Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)),Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [ih i,mul_sum]
    simp only [Fin.consEquiv_apply,weight,Fin.cons_zero,Fin.tail_cons]

/-- Shift the state left and use the recurrence in the final row. -/
def companion (c : Fin (n+1) → R) : Square R (n+1) :=
  .of fun i j => if i = Fin.last n then c j else if j.val = i.val+1 then 1 else 0

def window (a : ℕ → R) (n k : ℕ) (i : Fin (n+1)) := a (k+i.val)

def Recurs (c : Fin (n+1) → R) (a : ℕ → R) : Prop :=
  ∀ k, a (k+(n+1)) = ∑ i, c i * a (k+i.val)

theorem shift {c : Fin (n+1) → R} {a : ℕ → R} (h : Recurs c a) (k : ℕ) :
    companion c *ᵥ window a n k = window a n (k+1) := by
  funext i
  change ∑ j, companion c i j * window a n k j = _
  by_cases e : i = Fin.last n
  · subst i
    simp only [companion,of_apply,ite_true,window,Fin.val_last]
    rw [← h k,show k+1+n = k+(n+1) by omega]
  · have ne : i.val ≠ n := fun hi => e (Fin.ext hi)
    let u : Fin (n+1) := ⟨i.val+1, by omega⟩
    have eq (j : Fin (n+1)) : j.val = i.val+1 ↔ j = u := by rw [Fin.ext_iff]
    simp only [companion,of_apply,ite_eq_right e,eq,ite_mul,one_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true,window,u]
    rw [show k+(i.val+1) = k+1+i.val by omega]

theorem state {c : Fin (n+1) → R} {a : ℕ → R} (h : Recurs c a) (k : ℕ) :
    (companion c)^k *ᵥ window a n 0 = window a n k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',← mulVec_mulVec,ih,shift h]

/-- Read the first row of the power against the initial state. -/
def term (c initial : Fin (n+1) → R) (k : ℕ) :=
  (power (companion c) k).bind fun a =>
    (⟨∑ i, a 0 i * initial i, n+1⟩ : Measured Scalar R)

theorem term_spec {c : Fin (n+1) → R} {a : ℕ → R} (h : Recurs c a) (k : ℕ) :
    let z := term c (window a n 0) k
    z.value = a k ∧ z.cost = (n+1)^3 * Power.products k + (n+1) := by
  obtain ⟨v,b⟩ := power_spec (companion c) k
  simp only [term,Measured.bind,v,b]
  exact ⟨congrFun (state h k) 0,trivial⟩

end AlgorithmAnalysis.MatrixPower
