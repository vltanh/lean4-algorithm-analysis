module
public import AlgorithmAnalysis.Advanced.PlateExpectation
public meta import AlgorithmAnalysis.Advanced.PlateExpectation

/-! # Uniform plate draws
A draw selects any plate with equal probability, even an empty one.
The state gives the numbers of plates with one, two and three pieces.
-/
@[expose] public section
namespace CompletionTime
open AlgorithmAnalysis Plates

/- At two draws from two single portions, the two repeated choices
leave food. The other two choices finish the meal. -/
#guard unfinished 2 ⟨2,0,0⟩ 2 == 2
#guard (solve 2 ⟨2,0,0⟩).value == 3
#guard (solve 2 ⟨1,1,0⟩).value == 9/2
#guard (solve 3 ⟨3,0,0⟩).value == 11/2
#guard (solve 3 ⟨3,0,0⟩).cost == 20

/- With one occupied plate each piece costs three draws in expectation. -/
#guard (solve 3 ⟨0,0,1⟩).value == 9
#guard (solve 3 empty).value == 0
#guard (solve 0 empty).value == 0

example (n : ℕ) (s : State) (valid : s.live ≤ n) :
    HasSum (fun t : ℕ => (t : ℝ) * hit n s t) ((solve n s).value : ℝ) :=
  mean valid

end CompletionTime
