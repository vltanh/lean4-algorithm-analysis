module
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation
public import AlgorithmAnalysis.Graphs.Forests.SecondBest
public import AlgorithmAnalysis.Graphs.Forests.Arborescence
public meta import AlgorithmAnalysis.Graphs.Forests.SecondBest
public meta import AlgorithmAnalysis.Graphs.Forests.Arborescence

/-! # Tree weights and ties

In a triangle with equal long sides, swapping those sides preserves the
minimum weight. A strict increase requires removing the short side.
The directed example has negative cycles but admits a minimum tree
rooted at vertex 0.
-/
@[expose] public section
namespace SpanningTrees
open AlgorithmAnalysis

def triangle (w : ℤ) : EdgeArray 3 3 where
  x := ![0,0,1]
  y := ![1,2,2]
  w := ![w,2,2]

def totals (w : ℤ) :=
  let g := triangle w
  (Spanning.solve g).value.map fun (t,u) =>
    (Spanning.weight g t,u.map (Spanning.weight g))

#guard totals 1 == some (3,some 4)
#guard totals 2 == some (4,none)

def directed : EdgeArray 4 7 where
  x := ![0,0,1,2,1,2,3]
  y := ![1,2,2,1,3,3,2]
  w := ![6,9,-2,-3,5,1,-4]

def roads := (Arborescence.solve directed 0).value
#guard roads.map List.ofFn == some [true,false,true,false,false,true,false]
#guard roads.map (Arborescence.bill directed.w) == some 5
#guard (Arborescence.solve directed 1).value.isNone

end SpanningTrees
