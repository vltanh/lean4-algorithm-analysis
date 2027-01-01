module
public import AlgorithmAnalysis.DynamicProgramming.Fractional
public meta import AlgorithmAnalysis.DynamicProgramming.Fractional

/-! # Boxes or bulk goods

A box has a weight and a total value. Selling its contents by weight
allows the last box to be split. The two models use the same capacity.
-/
@[expose] public section
namespace Cargo
open AlgorithmAnalysis Fractional

def boxes : List (ℕ × ℕ) := [(30,120),(10,60),(20,100)]
def goods := boxes.map (item Prod.fst Prod.snd)
def bulk := solve goods 50
def sealedBoxes := Packing.pack Prod.fst Prod.snd 50 boxes

#eval bulk
#eval gain bulk.value.loads
#eval sealedBoxes.value.items
#guard bulk.value.price == 4
#guard used bulk.value.loads == 50
#guard gain bulk.value.loads == 240
#guard ceiling goods 50 bulk.value.price == 240
#guard sealedBoxes.value.gain == 220

theorem relaxation (xs : List (ℕ × ℕ)) (pos : ∀ x ∈ xs, 0 < x.1) (capacity : ℕ) :
    ((Packing.pack Prod.fst Prod.snd capacity xs).value.gain : ℚ) ≤
      gain (solve (xs.map (item Prod.fst Prod.snd)) capacity).value.loads :=
  bounds_pack pos Prod.snd capacity

end Cargo
