module
public import AlgorithmAnalysis.DataStructures.FrequencyVersions
public import AlgorithmAnalysis.DataStructures.SlidingMedian
public import AlgorithmAnalysis.DataStructures.Wavelet
public meta import AlgorithmAnalysis.DataStructures.FrequencyVersions
public meta import AlgorithmAnalysis.DataStructures.SlidingMedian
public meta import AlgorithmAnalysis.DataStructures.Wavelet

/-! # Which occurrence is at this rank?

Ranks and positions start at zero. A price can occur more than once.
The ranks in the deletion requests refer to the list at the time of
that request.
-/

@[expose] public section
namespace RankQueries
open AlgorithmAnalysis

def tickets := (LiveRanks.inventory 8 [5,3,7,3]).value
def first := LiveRanks.sell 8 tickets 4
def next := LiveRanks.sell 8 first.value.2 4
#eval (first.value.1,next.value.1)
#guard first.value.1 == some 3 && next.value.1 == some 3
#guard (LiveRanks.sell 8 next.value.2 4).value.1 == none
#guard (LiveRanks.sell 8 next.value.2 20).value.1 == some 7

def people := (LiveRanks.full 5).value
#guard (LiveRanks.removals 5 people [2,0,3,2]).value == [some 2,some 0,none,some 4]
#guard (LiveRanks.josephus 7 1).value == [1,3,5,0,4,2,6]
#guard (LiveRanks.josephus 0 8).value == []

/- Each width-four answer uses the smaller of the middle values.
The loss is the sum of the distances to that value. -/
def samples := [4,0,5,0,7,3]
#eval SlidingMedian.slide 8 4 samples
#guard (SlidingMedian.slide 8 4 samples).value == [(0,9),(0,12),(3,9)]

/- For a fixed series, compare a wavelet tree with prefix versions.
The same key range has height three in either representation. -/
def waves := Wavelet.build 3 samples
def roots := FrequencyVersions.build 3 samples
#guard waves.cost == 18 && roots.cost == 24
#guard (Wavelet.query waves.value 3 1 5 2).value == 5
#guard (FrequencyVersions.query roots.value 3 1 5 2).value == 5

theorem same_rank {h : ℕ} {xs : List ℕ} (bound : RangeRank.Bounded h xs)
    {l r k : ℕ} (lr : l ≤ r) (hr : r ≤ xs.length) (hk : k < r-l) :
    let a := Wavelet.query (Wavelet.build h xs).value h l r k
    let b := FrequencyVersions.query (FrequencyVersions.build h xs).value h l r k
    a.value = b.value ∧ a.cost = b.cost := by
  have wa := Wavelet.query_spec (Wavelet.build_spec h xs).1 bound lr hr hk
  have fr := FrequencyVersions.query_spec (FrequencyVersions.build_spec h xs).1 bound lr hr hk
  exact ⟨wa.1.unique fr.1, wa.2.trans fr.2.symm⟩

end RankQueries
