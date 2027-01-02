module
public import AlgorithmAnalysis.DataStructures.LazyRange
public import AlgorithmAnalysis.DataStructures.SegmentBoundary
public import AlgorithmAnalysis.Sequences.MaxSegment
public meta import AlgorithmAnalysis.DataStructures.LazyRange
public meta import AlgorithmAnalysis.DataStructures.SegmentBoundary
public meta import AlgorithmAnalysis.Sequences.MaxSegment

@[expose] public section
/-! # Maximum net gain on a contiguous interval

The input holds daily changes, including losses. A segment may be empty.
An index supports repeated queries after correcting a single observation.
All reported costs count comparisons of sums.
-/
open AlgorithmAnalysis AlgorithmAnalysis.MaxSegment

namespace Daily

def changes : List ℤ := [-5,4,-3,6,-8,5]
def initial := build changes
def corrected := MaxSegment.replace initial.value 2 2

#eval kadane [-5,-4,-1]
#eval nonempty [-5,-4,-1]
#eval kadane changes
#eval initial.cost
#eval query initial.value 0 6
#eval query corrected.value 0 6
#eval query corrected.value 2 5

#guard (kadane [-5,-4,-1]).value == 0
#guard (nonempty [-5,-4,-1]).value == some (-1)
#guard (nonempty []).value == none
#guard (kadane changes).value == 7
#guard initial.cost == 34
#guard corrected.cost == 13
#guard (query corrected.value 0 6).value == 12
#guard (query corrected.value 2 5).value == 8
#guard (query corrected.value 8 10).value == 0

def revise (index : Index) (k : ℕ) (x : ℤ) (i j : ℕ) := do
  let updated ← MaxSegment.replace index k x
  query updated i j

/-- Once the index has been paid for, combine an update with a query. -/
theorem revise_spec {xs : List ℤ} {index : Index} (ok : Indexed xs index)
    (k : ℕ) (x : ℤ) (i j : ℕ) :
    (revise index k x i j).Ensures
      (1 + 4 * Nat.clog 2 xs.length + budget xs.length)
      (Best (((xs.set k x).take j).drop i)) := by
  obtain ⟨valid,cost⟩ := replace_spec ok k x
  have step : (MaxSegment.replace index k x).Ensures
      (1 + 4 * Nat.clog 2 xs.length) (Indexed (xs.set k x)) := by
    refine ⟨?_,valid⟩
    rw [cost]
    split <;> omega
  apply step.bind (fun t => query t i j)
  intro t indexed
  simpa only [List.length_set] using (query_spec indexed i j).2

/- A segment stores a product. The first factor that takes it to 6 is
3 at position 2. A failed descent inspects the same number of levels. -/
def factors := (SegmentTree.build (fun i => i+1) 3 0).value
#guard (SegmentTree.seek (fun n => decide (6 ≤ n)) 3 factors 1).value == 2
#guard (SegmentTree.seek (fun n => decide (50000 ≤ n)) 3 factors 1).value == 8
#guard (SegmentTree.seek (fun n => decide (50000 ≤ n)) 3 factors 1).cost == 4

/- Assign on an interior interval, then double and add one everywhere.
The operation reports the sum before applying its tag. -/
section

open LazyRange
def before := (run (assign 3) 4 (.fill 0) 1 15).value.1
def after := run ⟨2,1⟩ 4 before 0 16
#guard after.value.2 == 42
#guard (run neutral 4 after.value.1 1 15).value.2 == 98
#guard (run neutral 4 before 1 15).value.2 == 42
#guard (run neutral 4 before 1 15).cost == 7
#guard (run neutral 4 after.value.1 0 16).cost == 0

end

end Daily
