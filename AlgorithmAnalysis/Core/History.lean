module
public import AlgorithmAnalysis.Core.Tabulate

/-!
# Tables whose entries may read the entire earlier prefix

At position `k` the step receives exactly the first `k` answers. Its
charges may account for a variable number of alternatives at each
position. Appending to the vector has no charge of its own.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
open Finset
variable {u α : Type}

def fill (step : (k : ℕ) → Vector α k → Measured u α) :
    (n : ℕ) → Measured u (Vector α n)
  | 0 => pure #v[]
  | k+1 => do
    let prior ← fill step k
    let x ← step k prior
    return prior.push x

/-- A predicate on positions serves as the invariant of the whole table. -/
def Entries (P : ℕ → α → Prop) {n : ℕ} (v : Vector α n) :=
  ∀ i (h : i < n), P i v[i]

theorem Entries.push {P : ℕ → α → Prop} {k : ℕ} {v : Vector α k} {x : α}
    (prior : Entries P v) (last : P k x) : Entries P (v.push x) := by
  intro i hi
  by_cases h : i < k
  · rw [Vector.getElem_push_lt h]
    exact prior i h
  · obtain rfl : i = k := by omega
    rw [Vector.getElem_push_eq]
    exact last

variable (step : (k : ℕ) → Vector α k → Measured u α)
  (P : ℕ → α → Prop) (budget : ℕ → ℕ)

/-- A relation on charges that is preserved by addition lifts from cells
to tables. Typical relations are equality and the order on the naturals. -/
theorem fill_rel (R : ℕ → ℕ → Prop) (zero : R 0 0)
    (add : ∀ {a b c d}, R a b → R c d → R (a+c) (b+d))
    (cell : ∀ k v, Entries P v →
      R (step k v).cost (budget k) ∧ P k (step k v).value) (n : ℕ) :
    R (fill step n).cost (∑ k ∈ range n, budget k) ∧
      Entries P (fill step n).value := by
  induction n with
  | zero =>
    simp only [fill,range_zero,sum_empty]
    exact ⟨zero,fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨charge,correct⟩ := cell k _ ih.2
    simp only [fill,then_cost,then_value,return_cost,return_value,Nat.add_zero,sum_range_succ]
    exact ⟨add ih.1 charge,ih.2.push correct⟩

theorem fill_exact
    (cell : ∀ k v, Entries P v →
      (step k v).cost = budget k ∧ P k (step k v).value) (n : ℕ) :
    (fill step n).cost = (∑ k ∈ range n, budget k) ∧
      Entries P (fill step n).value :=
  fill_rel step P budget Eq rfl (fun h g => congrArg₂ (· + ·) h g) cell n

theorem fill_spec (cell : ∀ k v, Entries P v → (step k v).Ensures (budget k) (P k))
    (n : ℕ) :
    (fill step n).Ensures (∑ k ∈ range n, budget k) (Entries P) :=
  fill_rel step P budget (· ≤ ·) (Nat.le_refl _) (fun h g => Nat.add_le_add h g) cell n

end AlgorithmAnalysis.Measured
