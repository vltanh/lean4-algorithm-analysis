import AlgorithmAnalysis.Advanced.GameTable
import AlgorithmAnalysis.Advanced.PrefixOrder
import AlgorithmAnalysis.Advanced.Taxicab
import AlgorithmAnalysis.Arithmetic.Bezout
import AlgorithmAnalysis.Arithmetic.BitCounts
import AlgorithmAnalysis.Arithmetic.Factorials
import AlgorithmAnalysis.Arithmetic.FloorSum
import AlgorithmAnalysis.Arithmetic.Mask
import AlgorithmAnalysis.Arithmetic.Roots
import AlgorithmAnalysis.Arithmetic.Sieve
import AlgorithmAnalysis.DataStructures.Distinct
import AlgorithmAnalysis.DataStructures.FenwickGrid
import AlgorithmAnalysis.DataStructures.FenwickOrder
import AlgorithmAnalysis.DataStructures.LazyRange
import AlgorithmAnalysis.DataStructures.LiChao
import AlgorithmAnalysis.DataStructures.Rectangle
import AlgorithmAnalysis.DataStructures.Reroot
import AlgorithmAnalysis.DataStructures.SegmentBoundary
import AlgorithmAnalysis.DataStructures.Subtree
import AlgorithmAnalysis.DataStructures.TreeMatching
import AlgorithmAnalysis.DynamicProgramming.Attendance
import AlgorithmAnalysis.DynamicProgramming.Bounded
import AlgorithmAnalysis.DynamicProgramming.Candies
import AlgorithmAnalysis.DynamicProgramming.Digits
import AlgorithmAnalysis.DynamicProgramming.Grundy
import AlgorithmAnalysis.Graphs.Paths.Discount
import AlgorithmAnalysis.Graphs.Traversal.Flood
import AlgorithmAnalysis.Sequences.Capacity
import AlgorithmAnalysis.Sequences.Coordinates
import AlgorithmAnalysis.Sequences.Enumeration
import AlgorithmAnalysis.Sequences.Gondola
import AlgorithmAnalysis.Sequences.Manacher
import AlgorithmAnalysis.Sequences.Mo
import AlgorithmAnalysis.Sequences.MoGrid
import AlgorithmAnalysis.Sequences.Prefixes
import AlgorithmAnalysis.Sequences.SubsetSum
import Mathlib.Algebra.Field.Rat

/-! Concrete checks at the interfaces, including failed searches and empty ranges. -/
open AlgorithmAnalysis
namespace Contest

#guard (Capacity.minimize [7,2,5,10,8] 2).value == 18
#guard (Capacity.minimize [0,0] 1).value == 0
#guard (Roots.root 1000 3).value == 10
#guard (Roots.root 999 3).value == 9
#guard (Bezout.inverse 7 23).value == some 10
#guard (Bezout.inverse 6 9).value == none
#guard (Bezout.solve 0 0 0).value == some (0,0)
#guard (Bezout.congruence 4 10 3).value == none
#guard (Bezout.merge 6 10 3 4).value == none
#guard (Bezout.merge 6 10 3 7).value.any (fun z => z % 6 == 3 && z % 10 == 7)
#guard Sieve.read (Sieve.build 169).value 0 169 == 13
#guard Sieve.read (Sieve.build 100).value 0 97 == 97
#guard Sieve.read (Sieve.segment 45 52 6 (fun p => decide p.Prime)).value 45 49 == 7

def stock := (Fenwick.build #[0,3,0,2,1]).value
#guard (Fenwick.select 4 stock).value == (3,3)
#guard (Fenwick.select 7 stock).value == (5,6)

def bank := (Fenwick.Dual.zero 8).value
def paid := (Fenwick.Dual.update bank 1 6 5).value
def net := (Fenwick.Dual.update paid 4 7 (-2)).value
#guard (Fenwick.Dual.sumRange net 2 7).value == 14
#guard (Fenwick.Dual.sumRange net 2 7).cost == 8

def grid := (Rectangle.build (fun i j => (i:ℤ) + j) 3 5).value
#guard (Rectangle.query grid 1 3 2 4).value == 16
#guard (Rectangle.query grid 1 1 0 5).value == 0
def changed := (Rectangle.update (fun _ _ => 0) 1 3 2 4 (-9)).value
#guard Rectangle.total changed 3 4 == -9
#guard Rectangle.total changed 4 4 == 0

open LazyRange
def before := (run (assign 3) 4 (.fill 0) 1 15).value.1
def after := run ⟨2,1⟩ 4 before 0 16
#guard after.value.2 == 42
#guard (run neutral 4 after.value.1 1 15).value.2 == 98
#guard (run neutral 4 before 1 15).value.2 == 42
#guard (run neutral 4 before 1 15).cost == 7
#guard (run neutral 4 after.value.1 0 16).cost == 0

open Mask
def x := Table.node (.cell 1) (.cell 2)
def y := Table.node (.cell 3) (.cell 4)
#guard entry (tr .sub false x) (fun _ => true) == 3
#guard entry (convolution .sub x y).value (fun _ => true) == 18
#guard entry (convolution .sup x y).value (fun _ => false) == 13
#guard entry (normalized x y).value (fun _ => false) == 11
#guard entry (normalized x y).value (fun _ => true) == 10

#guard (Coordinates.compress [4,9,2,4]).value == ([2,4,9],[1,2,0,1])
#guard (Coordinates.compress ([] : List ℕ)).value == ([],[])
#guard (BitCounts.interval 0 8).value == 12
#guard (BitCounts.counts 7).value == (3,9)
#guard (Enumeration.nested [1,4,7]).cost == 27
#guard (Enumeration.emit 0).value == [[]]
#guard (Enumeration.emit 2).value ==
  [[false,false],[false,true],[true,true],[true,false]]
#guard (Prefixes.countSum 0 [1,-1,0]).value == 3
#guard (Prefixes.countSum 0 []).cost == 1
#guard (Prefixes.xorRange (Prefixes.build [1,2,3,4]).value 1 4).value == 5
#guard (SubsetSum.meet [0,-3] [3,0] 0).value == 8
#guard (SubsetSum.missing [5,1,0,1,9]).value == 3
#guard (SubsetSum.missing []).value == 1

def factors := (SegmentTree.build (fun i => i+1) 3 0).value
#guard (SegmentTree.seek (fun n => decide (6 ≤ n)) 3 factors 1).value == 2
#guard (SegmentTree.seek (fun n => decide (50000 ≤ n)) 3 factors 1).value == 8
#guard (SegmentTree.seek (fun n => decide (50000 ≤ n)) 3 factors 1).cost == 4

def lines := (LiChao.build (-4) 3 [⟨2,-1⟩,⟨-3,1⟩,⟨0,-2⟩]).value
#guard (LiChao.query (-4) (-4) 100 3 lines).value == -9
#guard (LiChao.query (-4) 0 100 3 lines).value == -2
#guard (LiChao.query (-4) 3 100 3 lines).value == -8
#guard (LiChao.query (-4) 3 (-20) 3 lines).value == -20
#guard (LiChao.build 0 3 (List.replicate 6 ⟨1,1⟩)).cost == 18

def tree : Reroot.Forest := .cons (.cons .nil .nil) (.cons .nil .nil)
#guard (Reroot.solve tree).value == [4,4,6,6]
#guard (Reroot.solve tree).cost == 6
#guard (Reroot.solve .nil).value == [0]
#guard (Reroot.intervals tree).value == [(0,2),(1,2),(2,3)]
#guard (TreeMatching.matchDP tree).value == (1,2)
#guard (TreeMatching.coverDP tree).value == (2,1)

def forest := FenwickGrid.update 0 2 (FenwickGrid.blank 5 4) 0
def grown := (FenwickGrid.update 3 5 forest.value 2).value
#guard forest.cost == 9
#guard (FenwickGrid.rectangle grown 1 3 2 5).value == 5
#guard (FenwickGrid.rectangle grown 1 3 2 5).cost == 9
#guard (FenwickGrid.rectangle grown 0 4 0 5).value == 7
#guard (FenwickGrid.rectangle grown 1 1 1 1).value == 0

def roots := (Distinct.index 5 [1,2,1,3,1]).value
#guard roots.marks == 7
#guard (Distinct.query roots 5 1 4).value == 3
#guard (Distinct.fast roots 1 4).value == 3
#guard (Distinct.fast roots 1 4).cost == 1
#guard (Distinct.fast roots 0 2).value == 2
#guard (Distinct.fast roots 0 2).cost == 0
#guard (Distinct.fast roots 3 3).value == 0

#guard (MoGrid.snake 4).cost == 76
#guard (MoGrid.snake 1).cost == 1
#guard (MoGrid.snake 0).cost == 0
#guard (Mo.schedule 2 [(2,4),(0,3),(1,2),(1,2)]).value == [(1,2),(1,2),(0,3),(2,4)]

def evenParity : Digits.Machine 2 :=
  ⟨fun s i => if i=1 then 1-s else s,fun s => s==0⟩
#guard (Digits.count evenParity 2 0 [1,0,1]).value == 3
#guard (Digits.count evenParity 2 0 [1,0,1]).cost == 12
#guard (Digits.count evenParity 2 0 []).value == 1
#guard (Grundy.nim [2,3,1]).value == 0
#guard (Grundy.nim [3,3,4]).value == 4
#guard (Grundy.mex [2,0,0,1]).value == 3
#guard (Grundy.mex [0,1,2]).cost == 4

def factorials := Factorials.build ℚ 10
#guard factorials.cost == 21
#guard (Factorials.choose factorials.value 10 3).value == 120
#guard (Factorials.choose factorials.value 5 6).value == 0
#guard (Factorials.choose factorials.value 0 0).value == 1
#guard (Taxicab.diameter [(-5,3),(2,4),(1,-5)]).value == 14
#guard (Taxicab.shoelace [(0,0),(3,0),(0,2)]).value == 6
#guard (Taxicab.shoelace [(0,2),(3,0),(0,0)]).value == -6

def rooms := Flood.labels 3 (fun x : Fin 6 => decide (x.val % 3 ≠ 1))
#guard rooms.value[0] == rooms.value[3]
#guard rooms.value[2] != rooms.value[3]
#guard rooms.value[1] == none
#guard rooms.cost == 16

def fares : Closure.Input 3 := fun u v =>
  if u=0 ∧ v=1 then some 9 else if u=1 ∧ v=2 then some 3 else none
def sale := Discount.ticket fares 0 2 [(0,1,9),(1,2,3)]
#guard sale.cost == 29
#guard decide (sale.value = .val 7)
#guard decide ((Discount.ticket fares 2 0 [(0,1,9),(1,2,3)]).value = .inf)
def loop : Closure.Input 1 := fun _ _ => some (-1)
#guard decide ((Discount.ticket loop 0 0 [(0,0,-1)]).value = .neg)

#guard (GameTable.table GameTable.full 5).value == #v[0,1,2,3,4]
#guard (GameTable.table GameTable.full 5).cost == 15
#guard (GameTable.table (fun _ => []) 5).cost == 5

-- Ranks 0, 1, 2 stand for [1,1,1], [1,1,2], [1,2].
def adjacent := (SparseTable.build min (#[2,1] : Array ℕ)).value
#guard (PrefixOrder.common adjacent 0 2).value == 1
#guard (PrefixOrder.compareLE adjacent 0 1 3 2).value == false
#guard (PrefixOrder.compareLE adjacent 0 2 3 2).value == true
#guard (PrefixOrder.compareLE adjacent 2 0 1 3).value == true
#guard (PrefixOrder.compareLE adjacent 2 0 2 3).value == false
#guard (PrefixOrder.compareLE adjacent 0 2 1 2).cost == 0
#guard (PrefixOrder.compareLE adjacent 1 1 2 1).cost == 0

#guard (Bounded.solve [⟨3,5,2⟩,⟨2,4,4⟩] 7).value == 13
#guard (Bounded.solve [⟨0,5,7⟩,⟨1,9,0⟩] 0).value == 35
#guard (Bounded.solve [⟨0,5,7⟩,⟨1,9,0⟩] 0).cost == 3
#guard (Candies.count 4 [1,2,3]).value == 5
#guard (Candies.count 4 [1,2,3]).cost == 21
#guard (Candies.count 0 []).value == 1
#guard (Candies.count 4 [0,0,0]).cost == 27
#guard (Bezout.canonical 6 10 30 3 7).value == some 27
#guard (Bezout.canonical 0 10 0 (-3) 7).value == some (-3)
#guard (Grundy.strategy [2,3,1]).value == none
#guard (Grundy.strategy [2,3,1]).cost == 6
#guard (Grundy.strategy [3,3,4]).value == some [3,3,0]
#guard (Grundy.strategy [3,1]).value == some [1,1]
#guard (Flood.rooms 3 (fun x : Fin 6 => decide (x.val % 3 ≠ 1))).value == 2
#guard (Flood.rooms 1 (fun _ : Fin 4 => true)).value == 1
#guard (Flood.rooms 3 (fun _ : Fin 6 => false)).value == 0
#guard (Flood.rooms 0 (fun _ : Fin 0 => true)).value == 0
#guard (Candies.modular 3 4 [1,2,3]).value[4]? == some 2
#guard (Enumeration.materialize 5).cost == 160

#guard (Manacher.longest (#[] : Array ℕ)).value.length == 0
#guard (Manacher.longest #[1,1]).cost == 1
#guard (Manacher.longest #[1,2,1,2]).value.start == 0
#guard (Manacher.longest #[1,2,1,2]).value.length == 3
#guard (Manacher.longest #[8,1,2,2,1,6]).value.start == 1
#guard (Manacher.longest #[8,1,2,2,1,6]).value.length == 4
#guard (Manacher.both #[1,1,1,1]).value == (#[0,1,2,1],#[0,1,1,0])
#guard (Manacher.longest (Manacher.witness 100)).cost == 390

section
local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
def modTable := (Factorials.build (ZMod 7) 6).value
#guard (Factorials.choose modTable 6 3).value == 6
#guard (Factorials.arrangements modTable [2,2,2]).value == 6
#guard (Factorials.arrangements factorials.value [2,2,2]).value == 90
#guard (Factorials.arrangements factorials.value [0,3,0,2,1]).cost == 5
#guard (Factorials.arrangements factorials.value []).value == 1
def mx : Dense (ZMod 7) 1 := .node (.cell 1) (.cell 2)
def my : Dense (ZMod 7) 1 := .node (.cell 3) (.cell 4)
#guard entry (scaled 4 mx my).value (fun _ => false) == 4
#guard entry (scaled 4 mx my).value (fun _ => true) == 3
#guard (scaled 4 mx my).cost == 7
def binary : Dense (ZMod 2) 1 := .node (.cell 0) (.cell 1)
#guard entry (tr .xor false binary) (fun _ => false) == 1
#guard entry (tr .xor false binary) (fun _ => true) == 1
end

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

#guard (FloorSum.compute 10 7 3 4).value == 21
#guard (FloorSum.compute 10 7 (-3) (-4)).value == -29
#guard (FloorSum.interval (-3) 5 7 (-4) (-2)).value == -8
#guard (FloorSum.interval 5 (-3) 7 4 2).value == 0
#guard (FloorSum.compute 13 13 8 (-5)).cost == 6
#guard (FloorSum.compute 13 13 8 1000).cost == 6
#guard (FloorSum.compute 1 13 8 0).cost == 1

#guard (Gondola.solve 10 [7,2,3,9]).value == 3
#guard (Gondola.solve 10 [7,2,3,8]).value == 2
#guard (Gondola.solve 10 [7,2,3,8]).cost == 4
#guard (Gondola.solve 0 [0,0,0]).value == 2
#guard (Gondola.solve 10 []).value == 0
#guard (Attendance.solve Prod.fst Prod.snd [(0,2),(2,4),(3,3)]).value == 1
#guard (Attendance.solve Prod.fst Prod.snd [(1,3),(2,3),(1,2),(2,2)]).value == 2
#guard (Attendance.solve id Nat.succ (Attendance.times 1 7)).cost == 13
#guard (Attendance.solve id Nat.succ []).cost == 0
end Contest
