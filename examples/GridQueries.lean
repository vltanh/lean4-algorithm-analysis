module
public import AlgorithmAnalysis.DataStructures.FenwickGrid
public import AlgorithmAnalysis.DataStructures.Rectangle
public meta import AlgorithmAnalysis.DataStructures.FenwickGrid
public meta import AlgorithmAnalysis.DataStructures.Rectangle

/-! # Rectangle sums on a fixed grid and under point changes -/
@[expose] public section
namespace GridQueries
open AlgorithmAnalysis

/- The grid has value i + j in cell (i,j). Rows 1 and 2 contribute
7 and 9 on columns [2,4). -/
def grid := (Rectangle.build (fun i j => (i:ℤ) + j) 3 5).value
#guard (Rectangle.query grid 1 3 2 4).value == 16
#guard (Rectangle.query grid 1 1 0 5).value == 0
def changed := (Rectangle.update (fun _ _ => 0) 1 3 2 4 (-9)).value
#guard Rectangle.total changed 3 4 == -9
#guard Rectangle.total changed 4 4 == 0

/- A change at the origin reaches every level of both Fenwick trees.
The second change affects only rectangles that contain (2,3). -/
def forest := FenwickGrid.update 0 2 (FenwickGrid.blank 5 4) 0
def grown := (FenwickGrid.update 3 5 forest.value 2).value
#guard forest.cost == 9
#guard (FenwickGrid.rectangle grown 1 3 2 5).value == 5
#guard (FenwickGrid.rectangle grown 1 3 2 5).cost == 9
#guard (FenwickGrid.rectangle grown 0 4 0 5).value == 7
#guard (FenwickGrid.rectangle grown 1 1 1 1).value == 0

#eval FenwickGrid.rectangle grown 1 3 2 5

end GridQueries
