module
public import AlgorithmAnalysis.Arithmetic.BitCounts
public import AlgorithmAnalysis.Arithmetic.Factorials
public import AlgorithmAnalysis.Arithmetic.Mask
public import AlgorithmAnalysis.Sequences.Enumeration
public import Mathlib.Algebra.Field.Rat
public meta import AlgorithmAnalysis.Arithmetic.BitCounts
public meta import AlgorithmAnalysis.Arithmetic.Factorials
public meta import AlgorithmAnalysis.Arithmetic.Mask
public meta import AlgorithmAnalysis.Sequences.Enumeration
public meta import Mathlib.Algebra.Field.Rat

/-! # Bit tables, convolution and counting with repeated letters -/
@[expose] public section
namespace BitTables
open AlgorithmAnalysis

/- Count set bits in the integers from 0 through 7. -/
#guard (BitCounts.interval 0 8).value == 12
#guard (BitCounts.counts 7).value == (3,9)

/- Compare emitting words with writing out all their bits. -/
#guard (Enumeration.nested [1,4,7]).cost == 27
#guard (Enumeration.emit 0).value == [[]]
#guard (Enumeration.emit 2).value ==
  [[false,false],[false,true],[true,true],[true,false]]

#guard (Enumeration.materialize 5).cost == 160

/- Use the low and high leaves as the two entries of a one-bit table. -/
open Mask
def x := Table.node (.cell 1) (.cell 2)
def y := Table.node (.cell 3) (.cell 4)
#guard entry (tr .sub false x) (fun _ => true) == 3
#guard entry (convolution .sub x y).value (fun _ => true) == 18
#guard entry (convolution .sup x y).value (fun _ => false) == 13
#guard entry (normalized x y).value (fun _ => false) == 11
#guard entry (normalized x y).value (fun _ => true) == 10

/- A factorial table counts reorderings. A word with two copies of
each of three letters has 90 distinct arrangements, or 6 modulo 7. -/
def factorials := Factorials.build ℚ 10
#guard factorials.cost == 21
#guard (Factorials.choose factorials.value 10 3).value == 120
#guard (Factorials.choose factorials.value 5 6).value == 0
#guard (Factorials.choose factorials.value 0 0).value == 1

section
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
def modTable := (Factorials.build (ZMod 7) 6).value
#guard (Factorials.choose modTable 6 3).value == 6
#guard (Factorials.arrangements modTable [2,2,2]).value == 6
#guard (Factorials.arrangements factorials.value [2,2,2]).value == 90
#guard (Factorials.arrangements factorials.value [0,3,0,2,1]).cost == 5
#guard (Factorials.arrangements factorials.value []).value == 1

/- In the field modulo 7, the inverse of 2 is 4. In characteristic
two the sum and difference outputs of a butterfly coincide. -/
def mx : Dense (ZMod 7) 1 := .node (.cell 1) (.cell 2)
def my : Dense (ZMod 7) 1 := .node (.cell 3) (.cell 4)
#guard entry (scaled 4 mx my).value (fun _ => false) == 4
#guard entry (scaled 4 mx my).value (fun _ => true) == 3
#guard (scaled 4 mx my).cost == 7
def binary : Dense (ZMod 2) 1 := .node (.cell 0) (.cell 1)
#guard entry (tr .xor false binary) (fun _ => false) == 1
#guard entry (tr .xor false binary) (fun _ => true) == 1
end

end BitTables
