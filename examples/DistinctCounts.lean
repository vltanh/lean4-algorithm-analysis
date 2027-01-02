module
public import AlgorithmAnalysis.DataStructures.OfflineDistinct
public import AlgorithmAnalysis.Sequences.MoDistinct
public meta import AlgorithmAnalysis.DataStructures.OfflineDistinct
public meta import AlgorithmAnalysis.Sequences.MoDistinct

/-! # Distinct keys across a batch of intervals

Right-endpoint buckets and Mo ordering visit these requests in different
orders. Repeated intervals count separately and an empty interval has no keys.
-/
@[expose] public section
namespace DistinctCounts
open AlgorithmAnalysis

def labels := [1,2,1,3,1]
def requests := [(1,4),(0,2),(3,3),(2,4),(1,4)]
def sweep := OfflineDistinct.solve 4 labels requests
def moving := MoDistinct.solve 4 2 labels.toArray requests

#eval sweep.value
#eval moving

/- The bucket at 4 contains left endpoints 1, 2 and 1 in input order.
A left endpoint equal to zero requires no Fenwick reads. -/
#guard sweep.value == #[[],[],[2],[0],[3,2,3],[]]
#guard sweep.cost .read == 5
#guard moving.value == [((0,2),2),((1,4),3),((1,4),3),((3,3),0),((2,4),2)]
#guard moving.cost == MoGrid.walk (0,0) (moving.value.map Prod.fst)

/- Moving across the gap costs one edit per endpoint step, including
positions entered on expansion and removed on contraction. -/
def across := MoDistinct.visit labels.toArray (0,0) (MoDistinct.zero 4) [(0,1),(4,5)]
#guard across.value == [((0,1),1),((4,5),1)]
#guard across.cost == 9

end DistinctCounts
