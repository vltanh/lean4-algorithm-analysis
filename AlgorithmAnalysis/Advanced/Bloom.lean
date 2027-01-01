module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

/-! Bloom queries. A table is fixed before independent uniform addresses are
drawn. All probabilities and means are stated as integer sums over outcomes. -/

@[expose] public section
namespace AlgorithmAnalysis.Bloom
open Finset

variable {B : Type} (hit : B → Bool)
inductive Probes

def query : (k : ℕ) → (Fin k → B) → Measured Probes Bool
  | 0, _ => ⟨true, 0⟩
  | k+1, t =>
    if hit (t 0) then
      let y := query k (fun i => t i.succ)
      ⟨y.value, y.cost + 1⟩
    else ⟨false, 1⟩

theorem correct (k : ℕ) (t : Fin k → B) :
    ((query hit k t).value = true ↔ ∀ i, hit (t i) = true) ∧ (query hit k t).cost ≤ k := by
  induction k with
  | zero => simp [query]
  | succ k ih =>
    have h := ih (fun i => t i.succ)
    cases e : hit (t 0) <;> simp [query, e, Fin.forall_fin_succ, h.1, h.2]

variable [Fintype B]
def occupied := ∑ b, (hit b).toNat

/-- Numerator of the truncated geometric sum with denominator m^k. -/
def geometric (m x k : ℕ) := ∑ i ∈ range k, x^i * m^(k-i)

theorem recurrence (m x k : ℕ) :
    geometric m x (k+1) = x * geometric m x k + m^(k+1) := by
  unfold geometric
  rw [sum_range_succ', mul_sum]
  simp [pow_succ', mul_assoc]

theorem split_draws (k : ℕ) (f : (Fin (k+1) → B) → ℕ) :
    ∑ t, f t = ∑ b : B, ∑ t : Fin k → B, f (Fin.cons b t) := by
  let e := Fin.consEquiv (n := k) (fun _ => B)
  exact (Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)).symm.trans
    (Fintype.sum_prod_type _)

theorem totals (k : ℕ) :
    (∑ t, (query hit k t).value.toNat) = occupied hit ^ k ∧
    (∑ t, (query hit k t).cost) = geometric (Fintype.card B) (occupied hit) k := by
  induction k with
  | zero => simp [query, geometric]
  | succ k ih =>
    have step (b : B) (t : Fin k → B) :
        (query hit (k+1) (Fin.cons b t)).value.toNat =
          (hit b).toNat * (query hit k t).value.toNat ∧
        (query hit (k+1) (Fin.cons b t)).cost = (hit b).toNat * (query hit k t).cost + 1 := by
      cases hb : hit b <;> simp [query, hb]
    constructor
    · rw [split_draws, pow_succ']
      simp only [fun b t => (step b t).1, ← mul_sum, ih.1, ← sum_mul, occupied]
    · rw [split_draws, recurrence]
      simp only [fun b t => (step b t).2, sum_add_distrib, ← mul_sum, ih.2, ← sum_mul,
        sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_one,
        pow_succ', occupied]

/-- The outer seed can have any finite distribution encoded by multiplicities.
Its probes need not produce a deterministic occupied fraction. -/
theorem mixture {S : Type} [Fintype S] (tables : S → B → Bool) (k : ℕ) :
    (∑ s, ∑ t, (query (tables s) k t).value.toNat) = ∑ s, occupied (tables s) ^ k ∧
    (∑ s, ∑ t, (query (tables s) k t).cost) =
      ∑ s, geometric (Fintype.card B) (occupied (tables s)) k := by
  constructor
  · exact sum_congr rfl fun s _ => (totals _ _).1
  · exact sum_congr rfl fun s _ => (totals _ _).2

end AlgorithmAnalysis.Bloom
