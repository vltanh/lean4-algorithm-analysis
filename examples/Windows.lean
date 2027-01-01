module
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

/- Concatenation exposes any reversal of a window at a queue transfer. -/
def pieces := ["a", "b", "c", "d", "e"]
#eval Windows.aggregate (· ++ ·) 3 pieces
#guard (Windows.aggregate (· ++ ·) 3 pieces).value == ["abc", "bcd", "cde"].map some

theorem concatenate (xs : List String) (k : ℕ) :
    (Windows.aggregate (· ++ ·) (k + 1) xs).cost ≤ 3 * xs.length := by
  let : Std.Associative (fun a b : String => a ++ b) := ⟨fun _ _ _ => String.append_assoc⟩
  exact (Windows.aggregate_spec (· ++ ·) k xs).2

end Rolling
