module
public import AlgorithmAnalysis.Sequences.MonotoneWindow
public meta import AlgorithmAnalysis.Sequences.MonotoneWindow
public import AlgorithmAnalysis.DataStructures.SparseTable
public meta import AlgorithmAnalysis.DataStructures.SparseTable
public import AlgorithmAnalysis.Sequences.Windows
public import AlgorithmAnalysis.Sequences.Neighbors
public meta import AlgorithmAnalysis.Sequences.Windows
public meta import AlgorithmAnalysis.Sequences.Neighbors

/-! # Fixed windows and variable spans -/
@[expose] public section
namespace Rolling
open AlgorithmAnalysis

def prices : List ℤ := [100, 80, 60, 70, 60, 75, 85, 85]

/- A rolling high uses each full window of the chosen width. A stock span
counts back from today until the first strictly higher price or the start. -/
#eval Windows.maxima 3 prices
#eval Neighbors.stockSpans prices
#guard (Windows.maxima 3 prices).value == [100, 80, 70, 75, 85, 85].map some
#guard (Neighbors.stockSpans prices).value == [1, 1, 1, 2, 1, 4, 6, 7]
#guard (Windows.minima 9 prices).value == []

/- Keep the latest copy of a tied price. Deque compaction and key
comparisons have separate counters. -/
def rolling := MonotoneWindow.maxima 3 prices
#eval rolling.report [.test,.copy]
#guard rolling.value == (Windows.maxima 3 prices).value
#guard rolling.cost .test == 9
#guard rolling.cost .copy == 1

/-- For width four, an older low point is replaced just as it expires. -/
def plateaus := [0,1,1,0,1,1,0,1]
def lowPoints := MonotoneWindow.minima 4 plateaus
#eval lowPoints.report [.test,.copy]
#guard lowPoints.cost .test == 11
#guard lowPoints.cost .test == MonotoneWindow.limit 4 plateaus.length
#guard (MonotoneWindow.minima 1 plateaus).cost .test == 0
#guard (MonotoneWindow.minima 0 plateaus).value == []

theorem substitute (w : ℕ) (xs : List ℤ) :
    (MonotoneWindow.maxima w xs).value = (Windows.maxima w xs).value :=
  (MonotoneWindow.agrees w xs).2

/- Concatenation exposes any reversal of a window at a queue transfer. -/
def pieces := ["a", "b", "c", "d", "e"]
#eval Windows.aggregate (· ++ ·) 3 pieces
#guard (Windows.aggregate (· ++ ·) 3 pieces).value == ["abc", "bcd", "cde"].map some

theorem concatenate (xs : List String) (k : ℕ) :
    (Windows.aggregate (· ++ ·) (k + 1) xs).cost ≤ 3 * xs.length := by
  let : Std.Associative (fun a b : String => a ++ b) := ⟨fun _ _ _ => String.append_assoc⟩
  exact (Windows.aggregate_spec (· ++ ·) k xs).2

/- For arbitrary intervals in a fixed history, keep a sparse table. -/
def index := SparseTable.build max prices.toArray
#eval (index.cost, SparseTable.cells index.value.rows)
#eval index.value.query 2 5
#guard (index.value.query 2 5).value == some 70
#guard (index.value.query 2 5).cost == 1
#guard (index.value.query 5 5).value == none

theorem same_windows {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.IdempotentOp op] (xs : List α) (i k : ℕ)
    (fits : i+k < xs.length) :
    (Windows.aggregate op (k+1) xs).value[i]? =
      some (((SparseTable.build op xs.toArray).value.query i (i+(k+1))).value) := by
  rw [(Windows.aggregate_spec op k xs).1, Windows.slices_get, ite_eq_left fits,
    ((SparseTable.build_spec op xs.toArray).1.query_spec _ _).1,
    List.toList_toArray, List.take_drop]

end Rolling
