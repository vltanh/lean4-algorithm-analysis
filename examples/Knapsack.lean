module
public import AlgorithmAnalysis.DynamicProgramming.Bounded
public import AlgorithmAnalysis.DynamicProgramming.BoundedQueue
public import AlgorithmAnalysis.DynamicProgramming.Fractional
public import AlgorithmAnalysis.Sequences.Capacity
public import AlgorithmAnalysis.Sequences.Gondola
public import AlgorithmAnalysis.Sequences.SubsetSum
public meta import AlgorithmAnalysis.DynamicProgramming.Bounded
public meta import AlgorithmAnalysis.DynamicProgramming.BoundedQueue
public meta import AlgorithmAnalysis.DynamicProgramming.Fractional
public meta import AlgorithmAnalysis.Sequences.Capacity
public meta import AlgorithmAnalysis.Sequences.Gondola
public meta import AlgorithmAnalysis.Sequences.SubsetSum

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

/- Multiplicity limits still apply when an item is weightless. -/
#guard (Bounded.solve [⟨3,5,2⟩,⟨2,4,4⟩] 7).value == 13
#guard (Bounded.solve [⟨0,5,7⟩,⟨1,9,0⟩] 0).value == 35
#guard (Bounded.solve [⟨0,5,7⟩,⟨1,9,0⟩] 0).cost == 3

/- A residue queue handles an entire type in a pass over the capacities. -/
def stock : List Bounded.Item := [⟨3,5,2⟩,⟨2,4,4⟩,⟨0,7,1⟩]
def packed := BoundedQueue.solve stock 7
#guard packed.value == 20
#guard packed.cost .cell == 24
#guard (Bounded.solve stock 7).cost == 48
#guard (BoundedQueue.solve [⟨0,5,7⟩,⟨1,9,0⟩] 0).value == 35

example (c : ℕ) : (BoundedQueue.solve stock c).value = (Bounded.solve stock c).value :=
  BoundedQueue.agrees _ _

/- Subsets distinguish positions, so each zero doubles the number of
choices without changing the sum. -/
#guard (SubsetSum.meet [0,-3] [3,0] 0).value == 8
#guard (SubsetSum.missing [5,1,0,1,9]).value == 3
#guard (SubsetSum.missing []).value == 1

/- If order matters, choose a capacity that permits a cut into contiguous blocks. -/
#guard (Capacity.minimize [7,2,5,10,8] 2).value == 18
#guard (Capacity.minimize [0,0] 1).value == 0

/- Without a prescribed order, the lightest and heaviest riders may pair. -/
#guard (Gondola.solve 10 [7,2,3,9]).value == 3
#guard (Gondola.solve 10 [7,2,3,8]).value == 2
#guard (Gondola.solve 10 [7,2,3,8]).cost == 4
#guard (Gondola.solve 0 [0,0,0]).value == 2
#guard (Gondola.solve 10 []).value == 0

end Cargo
