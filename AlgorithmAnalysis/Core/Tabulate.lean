module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tabulating measured recurrences

A layer evaluates every cell against the same previous table. The vector
stores both the returned values and the charges, so reading a cell need
not evaluate its recurrence again.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
open Finset
variable {u α : Type} {n : ℕ}

def tabulate (f : Fin n → Measured u α) : Measured u (Fin n → α) :=
  let v := Vector.ofFn f
  ⟨fun i => (v[i]).value, ∑ i : Fin n, (v[i]).cost⟩

@[simp] theorem tabulate_value (f : Fin n → Measured u α) :
    (tabulate f).value = fun i => (f i).value := by
  simp [tabulate]

@[simp] theorem tabulate_cost (f : Fin n → Measured u α) :
    (tabulate f).cost = ∑ i, (f i).cost := by
  simp [tabulate]

theorem tabulate_spec (f : Fin n → Measured u α) (b : Fin n → ℕ) (P : Fin n → α → Prop)
    (cell : ∀ i, (f i).Ensures (b i) (P i)) :
    (tabulate f).Ensures (∑ i, b i) (fun v => ∀ i, P i (v i)) := by
  simp only [Ensures,tabulate_value,tabulate_cost]
  exact ⟨sum_le_sum fun i _ => (cell i).1,fun i => (cell i).2⟩

/-- The step indexed by `k` reads layer `k` and constructs layer `k+1`. -/
def layers (init : Fin n → α) (step : ℕ → (Fin n → α) → Fin n → Measured u α) :
    ℕ → Measured u (Fin n → α)
  | 0 => .pure init
  | k+1 => (layers init step k).bind fun v => tabulate (step k v)

variable (init : Fin n → α) (step : ℕ → (Fin n → α) → Fin n → Measured u α)

@[simp] theorem layer_zero : (layers init step 0).value = init := rfl

theorem layer_succ (k) :
    (layers init step (k+1)).value =
      fun i => (step k (layers init step k).value i).value := by
  simp only [layers,bind,tabulate_value]

theorem layers_cost (k) :
    (layers init step k).cost =
      ∑ j ∈ range k, ∑ i, (step j (layers init step j).value i).cost := by
  induction k with
  | zero => simp [layers,pure]
  | succ k ih => simp only [layers,bind,tabulate_cost,Finset.sum_range_succ,ih]

theorem layers_spec (P : ℕ → Fin n → α → Prop) (b : ℕ → Fin n → ℕ)
    (base : ∀ i, P 0 i (init i))
    (cell : ∀ k v, (∀ j, P k j (v j)) →
      ∀ i, (step k v i).Ensures (b k i) (P (k+1) i)) (k) :
    (layers init step k).Ensures (∑ j ∈ range k, ∑ i, b j i)
      (fun v => ∀ i, P k i (v i)) := by
  induction k with
  | zero => exact ⟨Nat.zero_le _,base⟩
  | succ k ih =>
    rw [layers,Finset.sum_range_succ]
    exact ih.bind _ (fun v hv => tabulate_spec _ _ _ (cell k v hv))

/-- A uniform cell rule gives an exact rectangular count. -/
theorem layers_uniform (P : ℕ → Fin n → α → Prop) (c : ℕ)
    (base : ∀ i, P 0 i (init i))
    (cell : ∀ k v, (∀ j, P k j (v j)) → ∀ i,
      (step k v i).cost = c ∧ P (k+1) i (step k v i).value) (k : ℕ) :
    (layers init step k).cost = k * (n * c) ∧
      ∀ i, P k i ((layers init step k).value i) := by
  induction k with
  | zero => exact ⟨by simp [layers,pure],base⟩
  | succ k ih =>
    have cells := cell k _ ih.2
    rw [layers]
    simp only [bind,tabulate_cost,tabulate_value]
    refine ⟨?_,fun i => (cells i).2⟩
    rw [ih.1,Nat.succ_mul]
    congr 1
    simp [fun i => (cells i).1]

end AlgorithmAnalysis.Measured
