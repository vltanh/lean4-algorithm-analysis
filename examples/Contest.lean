import AlgorithmAnalysis.Arithmetic.Bezout
import AlgorithmAnalysis.Arithmetic.Roots
import AlgorithmAnalysis.Arithmetic.Mask
import AlgorithmAnalysis.Arithmetic.Sieve
import AlgorithmAnalysis.DataStructures.FenwickOrder
import AlgorithmAnalysis.DataStructures.Rectangle
import AlgorithmAnalysis.DataStructures.LazyRange
import AlgorithmAnalysis.Sequences.Capacity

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
end Contest
