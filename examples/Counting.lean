module
public import AlgorithmAnalysis.DynamicProgramming.Candies
public import AlgorithmAnalysis.DynamicProgramming.Digits
public import AlgorithmAnalysis.DynamicProgramming.RequiredPattern
public meta import AlgorithmAnalysis.DynamicProgramming.Candies
public meta import AlgorithmAnalysis.DynamicProgramming.Digits
public meta import AlgorithmAnalysis.DynamicProgramming.RequiredPattern

/-! # Counting accepted numbers and bounded distributions -/
@[expose] public section
namespace Counting
open AlgorithmAnalysis

/- Fixed-width words include every leading zero. -/
def evenParity : Digits.Machine 2 :=
  ⟨fun s i => if i=1 then 1-s else s,fun s => s==0⟩
#guard (Digits.count evenParity 2 0 [1,0,1]).value == 3
#guard (Digits.count evenParity 2 0 [1,0,1]).cost == 12
#guard (Digits.count evenParity 2 0 []).value == 1

/- The decimal representation of zero has one digit. Padding before
the first nonzero digit does not trigger this rejection rule. -/
def noZero : Digits.Machine 2 :=
  ⟨fun s d => if d = 0 then 1 else s,fun s => s == 0⟩
#guard Digits.canonical 10 101 == [1,0,1]
#guard Digits.canonical 2 0 == [0]
#guard (Digits.interval noZero 10 0 0 0).value == 0
#guard (Digits.interval noZero 10 0 0 100).value == 90
#guard (Digits.interval noZero 10 0 8 12).value == 4
#guard (Digits.interval noZero 10 0 8 12).cost == 90
#guard (Digits.interval noZero 10 0 19 11).cost == 0
#guard (Digits.interval evenParity 2 0 1 5).value == 2

/- A distribution has a prescribed total and a cap at each position. -/
#guard (Candies.count 4 [1,2,3]).value == 5
#guard (Candies.count 4 [1,2,3]).cost == 21
#guard (Candies.count 0 []).value == 1
#guard (Candies.count 4 [0,0,0]).cost == 27

#guard (Candies.modular 3 4 [1,2,3]).value[4]? == some 2

/- The word 000 contains 00 twice but contributes once, alongside
001 and 100. The absorbing state remembers the first occurrence. -/
#guard (RequiredPattern.count [0,0] 2 3).value == 3
#guard (RequiredPattern.count [0,0] 2 3).cost .transition == 18
#guard (RequiredPattern.count [] 2 3).value == 8
#guard (RequiredPattern.count [1] 1 8).value == 0

end Counting
