module
public import AlgorithmAnalysis.DataStructures.Fenwick
public meta import AlgorithmAnalysis.DataStructures.Fenwick

/-! # Inventory changes and corrections

Use a prefix table when the data is fixed. A Fenwick tree lets a correction
affect later sums without rebuilding the table. Both use intervals `[l, r)`.
-/
@[expose] public section
namespace Inventory
open AlgorithmAnalysis

def changes : Array ℤ := #[5, -2, 7, -1, 3]
def table := RangeSums.build changes
def tree := Fenwick.build changes

#eval (table.cost, tree.cost)
#eval RangeSums.query table.value 1 4
#eval Fenwick.query tree.value 1 4
#guard table.cost == 5 && tree.cost == 3
#guard (RangeSums.query table.value 1 4).value == 4
#guard (Fenwick.query tree.value 1 4).value == 4
#guard (RangeSums.query table.value 1 4).cost == 2
#guard (Fenwick.query tree.value 1 4).cost == 2

theorem agree (a : Array ℤ) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ a.size) :
    (RangeSums.query (RangeSums.build a).value l r).value =
    (Fenwick.query (Fenwick.build a).value l r).value :=
  ((RangeSums.build_spec a).1.query_spec hl hr).1.trans
    ((Fenwick.build_spec a).1.query_spec hl hr).1.symm

/-- The delivery at index 2 was short by 3. -/
def corrected := Fenwick.add tree.value 2 (-3)
#eval (corrected.cost, Fenwick.query corrected.value 1 4)
#guard (Fenwick.query corrected.value 1 4).value == 1

theorem corrected_sum (a : Array ℤ) (i : ℕ) (δ : ℤ) {l r : ℕ}
    (hl : l ≤ r) (hr : r ≤ a.size) :
    let t := (Fenwick.add (Fenwick.build a).value i δ).value
    (Fenwick.query t l r).value =
      ∑ k ∈ Finset.Ico l r, RangeSums.bump (RangeSums.readArray a) i δ k := by
  have ok := (Fenwick.build_spec a).1
  have updated := (ok.add_spec i δ).1
  exact (updated.query_spec hl hr).1

/- To apply a credit to a whole interval, record its endpoints in a difference
array. Recovery starts with a sentinel zero, followed by the daily credits. -/
def credits := do
  let d ← RangeSums.rangeAdd (RangeSums.empty 5) 1 4 3
  RangeSums.rangeAdd d 2 5 (-1)

#eval (credits.cost, RangeSums.recover credits.value)
#guard credits.cost == 4
#guard (RangeSums.recover credits.value).value == #[0, 0, 3, 2, 2, -1]

/- A Fenwick tree on differences can answer a point query between credits. -/
def first := Fenwick.rangeAdd (Fenwick.start 5).value 1 4 3
def both := Fenwick.rangeAdd first.value 2 5 (-1)
#eval (Fenwick.point first.value 3, Fenwick.point both.value 3)
#guard (Fenwick.point first.value 3).value == 3
#guard (Fenwick.point both.value 3).value == 2

end Inventory
