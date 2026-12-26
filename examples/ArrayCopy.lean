module
public import AlgorithmAnalysis.RAM.Loops
public import AlgorithmAnalysis.RAM.Charges

@[expose] public section
/-! # Copy an array prefix and price the instructions

The register `n` selects the prefix. One iteration copies `src[i]` into `dst[i]`.
The loop rule pays for the guard and increment as well as the body.
-/
open AlgorithmAnalysis AlgorithmAnalysis.RAM
namespace ArrayCopy

def copy : Program :=
  .forLt "i" "n" (.setNatArray "dst" (.reg "i") (.get "src" (.reg "i")))

/-- The source stays intact and the suffix of the destination keeps its old values. -/
def Copied (s : Memory) (j : ℕ) (t : Memory) : Prop :=
  t.natArray "src" = s.natArray "src" ∧
    ∀ k, t.natArray "dst" k = if k < j then s.natArray "src" k else s.natArray "dst" k

theorem copy_spec (s : Memory) :
    Within copy s (3 * s.nat "n" + 2) (Copied s (s.nat "n")) := by
  unfold copy
  refine (Within.forLt (c := 1) (Copied s) (by decide) rfl ?_ ?_).mono le_rfl
    (fun _ h => h.1)
  · simp [Copied]
  · rintro j t _ hi hn ⟨src, dst⟩
    apply Within.of_wp
    rw [wp_setNatArray]
    refine ⟨le_rfl, hi, hn, ?_, ?_⟩
    · simpa using src
    · intro k
      by_cases eq : k = j
      · simp [eq, hi, src]
      · simp [hi, eq, dst, show k < j + 1 ↔ k < j by omega]

/-- Charge reads and expression nodes as well as each assignment and test. -/
theorem copy_bill (s : Memory) :
    ∃ u t, Charges.Bill Charges.fee copy s u t ∧
      u ≤ 4 * (3 * s.nat "n" + 2) ∧ Copied s (s.nat "n") t :=
  Charges.within (copy_spec s) (by decide)

end ArrayCopy
