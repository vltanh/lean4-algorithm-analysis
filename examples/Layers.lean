module
public import AlgorithmAnalysis.DynamicProgramming.Pascal
public meta import AlgorithmAnalysis.DynamicProgramming.Pascal

@[expose] public section
/-!
# How much of Pascal's triangle should be filled?

A client needing a row can reuse the proof of each cell. A client
needing just one coefficient can take a smaller rectangle instead.
-/
open AlgorithmAnalysis AlgorithmAnalysis.Pascal
namespace Coefficients

/-- The invariant states what a single column holds at layer `j`. -/
def cell {width : ℕ} (j : ℕ) (i : Fin width) (value : ℕ) :=
  value = j.choose (i.val + 1)

/-- The table proof needs only initialization and a proof of the local rule. -/
theorem all_columns (n width : ℕ) :
    (row n width).cost = n * width ∧
      ∀ i, cell n i ((row n width).value i) := by
  have initial (i : Fin width) : cell 0 i 0 :=
    (Nat.choose_eq_zero_of_lt (by omega : 0 < i.val+1)).symm
  simpa only [row, Nat.mul_one] using
    Measured.layers_uniform (fun _ : Fin width => 0) advance cell 1
      initial (fun _ prev correct => advance_spec prev correct) n

def firstCols (n width : ℕ) :=
  (fun r => (List.finRange width).map r) <$> row n width

#eval firstCols 10 4
#eval byRows 10 4
#eval single 10 4

#guard (firstCols 10 4).value == [10,45,120,210]
#guard (byRows 10 4).cost == 40
#guard (single 10 4).cost == 24
#guard (single 10 4).value == 210
#guard (single 3 9).value == 0

/-- Any interior choice saves at least one addition. -/
theorem cheaper {n k : ℕ} (pos : 0 < k) (lt : k < n) :
    (single n k).value = (byRows n k).value ∧
      (single n k).cost < (byRows n k).cost := by
  obtain ⟨answer, count⟩ := savings n k
  have h : 0 < min k (n-k) := lt_min pos (by omega)
  exact ⟨answer.symm, count.symm ▸ Nat.lt_add_of_pos_right (Nat.pow_pos h)⟩

end Coefficients
