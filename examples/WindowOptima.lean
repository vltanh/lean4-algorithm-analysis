module
public import AlgorithmAnalysis.Sequences.DistinctWindow
public import AlgorithmAnalysis.Sequences.Histogram
public import AlgorithmAnalysis.Sequences.LengthBounded
public meta import AlgorithmAnalysis.Sequences.DistinctWindow
public meta import AlgorithmAnalysis.Sequences.Histogram
public meta import AlgorithmAnalysis.Sequences.LengthBounded

/-! # Choosing an interval -/
@[expose] public section
namespace WindowOptima
open AlgorithmAnalysis

/- The same maximum length occurs at different starts. -/
def songs := DistinctWindow.longest ["a","b","a","c","b","a"]
#eval songs
#guard songs.value == ⟨1,3⟩
#guard songs.cost == 12
#guard (DistinctWindow.longest ([] : List String)).value == ⟨0,0⟩

/- A short bar closes the rectangle spanning heights 5 and 6. -/
def bars := Histogram.largest [2,1,5,6,2,3]
#eval bars
#guard bars.value == 10 && bars.cost == 12
#guard (Histogram.largest [4,4,4]).value == 12

/- Require at least two entries. The entire optimum can occur before
the deque reaches its full width. -/
#guard (TrailingMin.minima 2 [4,1,6,3,5]).value == [some 4,some 1,some 1,some 1,some 3]
def early := LengthBounded.solve 2 5 [3,6,-10,1,-4]
#eval early.report [.test,.copy]
#guard early.value == some 9
#guard (LengthBounded.solve 2 3 [-5,-1,-3]).value == some (-4)
#guard (LengthBounded.solve 0 3 [-5,-1,-3]).value == some 0
#guard (LengthBounded.solve 4 6 [-5,-1,-3]).value == none

end WindowOptima
