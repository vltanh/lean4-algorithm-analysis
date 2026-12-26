module
public import AlgorithmAnalysis.DynamicProgramming.Cutting
public import AlgorithmAnalysis.DynamicProgramming.MatrixChain
public meta import AlgorithmAnalysis.DynamicProgramming.Cutting
public meta import AlgorithmAnalysis.DynamicProgramming.MatrixChain

/-!
# Compare a proposed solution with an optimum

A trial counts one alternative considered during planning. The objective
counts coins, measures revenue or counts scalar multiplications.
-/

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Cutting
namespace Planning

/- The greedy choice of 4 would need two further coins. -/
#eval change [1,3,4] 6
#guard (change [1,3,4] 6).value == some [3,3]
#guard (change [1,3,4] 6).cost == 18
#guard (change [0,4,6] 5).value == none

theorem impossible (coins : List ℕ) (n : ℕ) :
    (change coins n).value = none ↔ ¬ ∃ xs, Fits id coins n xs :=
  (change_spec coins n).2.none_iff

/-- Any proposed way of making change bounds the length of the answer. -/
theorem at_most {coins proposed answer : List ℕ} {n : ℕ}
    (found : (change coins n).value = some answer)
    (feasible : Fits id coins n proposed) :
    answer.length ≤ proposed.length :=
  (change_spec coins n).2.le found feasible

def offers : List (ℕ × ℤ) := [(1,1),(2,5),(3,8),(4,9)]
#eval rod offers 4
#guard (rod offers 4).value == some [(2,5),(2,5)]
#guard (rod offers 4).cost == 16
#guard (rod [(2,-10),(4,-11)] 4).value == some [(4,-11)]

/-- Minimize shipping fees for a required capacity, with no excess allowed.
Entries are (capacity, fee). A small package may be used repeatedly. -/
def shipping (packages : List (ℕ × ℤ)) (capacity : ℕ) :=
  solve Prod.fst Prod.snd packages capacity

theorem shipping_spec (packages : List (ℕ × ℤ)) (capacity : ℕ) :
    (shipping packages capacity).cost = capacity * packages.length ∧
      Minimize.Optimal (total Prod.snd) (Fits Prod.fst packages capacity)
        (shipping packages capacity).value :=
  solve_spec _ _ _ _

#guard (shipping offers 4).value == some [(1,1),(1,1),(1,1),(1,1)]

def orderABC := MatrixChain.optimize [10,100,5,50]

#eval orderABC
#guard orderABC.cost == 4
#guard orderABC.value == some ⟨.join (.join (.leaf 0) (.leaf 1)) (.leaf 2),7500⟩
#guard (MatrixChain.optimize [30,35,15,5,10,20,25]).value.map MatrixChain.Plan.work == some 15125
#guard (MatrixChain.optimize [10]).value == none

theorem split_trials (dims : List ℕ) :
    let n := dims.length - 1
    6 * (MatrixChain.optimize dims).cost + n = n^3 :=
  (MatrixChain.optimize_spec dims).1

end Planning
