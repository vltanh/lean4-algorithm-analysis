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
namespace AlgorithmAnalysis

/-- Materialize a finite function so repeated reads share the computed values. -/
@[macro_inline] def cache {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  fun i => a[i]'i.isLt
@[simp] theorem cache_at {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) : cache f i = f i := by
  simp [cache]

end AlgorithmAnalysis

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

/-- A table of equally priced cells shares the cached function on the right. -/
theorem tabulate_exact (f : Fin n → Measured u α) (g : Fin n → α) (c : ℕ)
    (entry : ∀ i, f i = ⟨g i, c⟩) :
    tabulate f = ⟨cache g, n * c⟩ := by
  have eq : f = fun i => ⟨g i, c⟩ := funext entry
  subst f
  rw [tabulate, Measured.mk.injEq]
  constructor
  · funext i
    simp
  · simp

/-- Charge one call per entry of a materialized table. -/
def materialize (unit : Type) (g : Fin n → α) :=
  tabulate fun i => tick unit (g i)

theorem materialize_exact (unit : Type) (g : Fin n → α) :
    materialize unit g = ⟨cache g, n⟩ := by
  simpa only [materialize, Nat.mul_one] using tabulate_exact (fun i => tick unit (g i)) g 1 (fun _ => rfl)

/-- Evaluate the cells of a rectangular table once in row order. -/
def matrix {m : ℕ} (unit : Type) (g : Fin n → Fin m → α) :=
  tabulate fun i => materialize unit (g i)

theorem matrix_exact {m : ℕ} (unit : Type) (g : Fin n → Fin m → α) :
    matrix unit g = ⟨cache (fun i => cache (g i)), n * m⟩ :=
  tabulate_exact _ (fun i => cache (g i)) m (fun i => materialize_exact unit (g i))

/-- A uniform per-entry bound gives a budget for the whole table. -/
theorem tabulate_uniform (f : Fin n → Measured u α) (g : Fin n → α) (c : ℕ)
    (entry : ∀ i, (f i).Ensures c (· = g i)) :
    (tabulate f).Ensures (n * c) (· = g) := by
  obtain ⟨cost, values⟩ := tabulate_spec f (fun _ => c) (fun i a => a = g i) entry
  exact ⟨by simpa using cost, funext values⟩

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
