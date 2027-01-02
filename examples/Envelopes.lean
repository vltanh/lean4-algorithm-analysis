module
public import AlgorithmAnalysis.DynamicProgramming.SquaredJumps
public meta import AlgorithmAnalysis.DynamicProgramming.SquaredJumps

/-! # Lower envelopes and squared jumps -/
@[expose] public section
namespace Envelopes
open AlgorithmAnalysis

/- An envelope stores lines on the integer interval [-4,4). The
initial ceiling can be better than every line. -/
def lines := (LiChao.build (-4) 3 [⟨2,-1⟩,⟨-3,1⟩,⟨0,-2⟩]).value
#guard (LiChao.query (-4) (-4) 100 3 lines).value == -9
#guard (LiChao.query (-4) 0 100 3 lines).value == -2
#guard (LiChao.query (-4) 3 100 3 lines).value == -8
#guard (LiChao.query (-4) 3 (-20) 3 lines).value == -20
#guard (LiChao.build 0 3 (List.replicate 6 ⟨1,1⟩)).cost == 18

/- The same lines arrive by nonincreasing slope. The first query sees an
empty set. Later queries use progressively larger coordinates. -/
def requests : List MonotoneHull.Request := [
  .ask (-4),.add ⟨2,-1⟩,.add ⟨0,-2⟩,.ask (-4),
  .add ⟨0,0⟩,.ask 0,.add ⟨-3,1⟩,.ask 3]

def answers := MonotoneHull.solve requests

#guard List.zipWith (fun x f => f.map (LiChao.eval · x)) [-4,-4,0,3] answers.value ==
  [none,some (-9),some (-2),some (-8)]
#guard answers.cost .inspect ≤ 12
#guard answers.cost .copy ≤ 4

/- At fee 2 it pays to visit height 3 before height 6. A fee of 20
makes a direct jump cheaper. -/
#guard (SquaredJumps.solve 2 0 6 [3]).value == 22
#guard (SquaredJumps.solve 20 0 6 [3]).value == 56
#guard (SquaredJumps.solve (-1) 3 3 [3,3]).value == -3

example (k s t : ℤ) (xs : List ℤ) (h : (s::(xs ++ [t])).Pairwise (· ≤ ·)) :
    (SquaredJumps.solve k s t xs).value ≤ (t-s)^2+k :=
  (SquaredJumps.solve_spec k s t xs h).1.bound [] (List.nil_sublist _)

end Envelopes
