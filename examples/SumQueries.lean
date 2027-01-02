module
public import AlgorithmAnalysis.Sequences.FourSum
public import AlgorithmAnalysis.Sequences.MergedSums
public import AlgorithmAnalysis.Sequences.PrefixCounts
public meta import AlgorithmAnalysis.Sequences.FourSum
public meta import AlgorithmAnalysis.Sequences.MergedSums
public meta import AlgorithmAnalysis.Sequences.PrefixCounts

/-! # Counts and witnesses from sums -/
@[expose] public section
namespace SumQueries
open AlgorithmAnalysis

/- Repeated prefixes match each other in pairs. Querying before insertion
excludes every empty interval even when the target is zero. -/
def signed := PrefixCounts.hashed 0 [2,-2,0,2,-2]
#eval signed
#guard signed.value == 7 && signed.cost == 11

def positive := [2,1,3,2,1]
#guard (PrefixCounts.hashed 3 positive).value == 3
#guard (PrefixCounts.twoPointers 3 positive).value == 3
#guard (PrefixCounts.twoPointers 1 [2,2,2,2]).cost == 7

/- Overwriting a pair with the same sum preserves disjointness. -/
def hit := FourSum.find #[4,4,4,4] 16
#eval hit
#guard hit.value == some (0,1,2,3)
#guard (FourSum.find #[4,4,4] 16).value == none
#guard (FourSum.find #[4,4,4] 16).cost == 6

/- The same tied keys contribute sums of weights to a merge and
products of weights to a count of matching pairs. -/
def left : List CountJoin.Row := [(1,2),(4,3)]
def right : List CountJoin.Row := [(1,5),(2,2),(4,1)]
#guard (CountJoin.merge left right).value == [(1,7),(2,2),(4,4)]
#guard (CountJoin.join left right).value == 2*5 + 3*1
#guard (CountJoin.join left right).cost == 3

/- Equal sums share a row. A zero doubles every multiplicity. -/
def rows := MergedSums.grow id 0 [1,1,0]
#eval rows
#guard rows.value == [(0,2),(1,4),(2,2)]
#guard (MergedSums.meet [1,1,0] [-1,-1] 0).value == 12
#guard (MergedSums.meet [-2,-4] [2,4] (-1)).cost == 15

end SumQueries
