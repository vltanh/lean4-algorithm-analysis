module
public import AlgorithmAnalysis.Advanced.Alias
public import AlgorithmAnalysis.Advanced.Bloom
public import AlgorithmAnalysis.Advanced.CutValues
public import AlgorithmAnalysis.Advanced.FirstFit
public import AlgorithmAnalysis.Advanced.GameOutcomes
public import AlgorithmAnalysis.Advanced.Hirschberg
public import AlgorithmAnalysis.Advanced.QueuePaths
public import AlgorithmAnalysis.Advanced.Reservoir
public import AlgorithmAnalysis.Advanced.Smawk
public import AlgorithmAnalysis.DataStructures.BeatsRange
public import AlgorithmAnalysis.DataStructures.Trie
public import AlgorithmAnalysis.DynamicProgramming.Change
public import AlgorithmAnalysis.DynamicProgramming.MonotoneRows
public import AlgorithmAnalysis.DynamicProgramming.Palindrome
public import AlgorithmAnalysis.DynamicProgramming.Scheduling
public import AlgorithmAnalysis.Graphs.Forests.SecondBest
public import AlgorithmAnalysis.Graphs.Paths.AllPairs
public import AlgorithmAnalysis.Graphs.Traversal.Kahn
public import AlgorithmAnalysis.Graphs.Traversal.Metrics
public import AlgorithmAnalysis.Sequences.BurrowsWheeler
public import AlgorithmAnalysis.Sequences.Mo
public meta import AlgorithmAnalysis.Advanced.Alias
public meta import AlgorithmAnalysis.Advanced.Bloom
public meta import AlgorithmAnalysis.Advanced.CutValues
public meta import AlgorithmAnalysis.Advanced.FirstFit
public meta import AlgorithmAnalysis.Advanced.GameOutcomes
public meta import AlgorithmAnalysis.Advanced.Hirschberg
public meta import AlgorithmAnalysis.Advanced.QueuePaths
public meta import AlgorithmAnalysis.Advanced.Reservoir
public meta import AlgorithmAnalysis.Advanced.Smawk
public meta import AlgorithmAnalysis.DataStructures.BeatsRange
public meta import AlgorithmAnalysis.DataStructures.Trie
public meta import AlgorithmAnalysis.DynamicProgramming.Change
public meta import AlgorithmAnalysis.DynamicProgramming.MonotoneRows
public meta import AlgorithmAnalysis.DynamicProgramming.Palindrome
public meta import AlgorithmAnalysis.DynamicProgramming.Scheduling
public meta import AlgorithmAnalysis.Graphs.Forests.SecondBest
public meta import AlgorithmAnalysis.Graphs.Paths.AllPairs
public meta import AlgorithmAnalysis.Graphs.Traversal.Kahn
public meta import AlgorithmAnalysis.Graphs.Traversal.Metrics
public meta import AlgorithmAnalysis.Sequences.BurrowsWheeler
public meta import AlgorithmAnalysis.Sequences.Mo
public import Mathlib.Data.Fin.VecNotation

/-! # Inputs that distinguish similar guarantees -/
@[expose] public section
namespace Catalogue
open AlgorithmAnalysis

/- The last blocked vertex has no outgoing arc. -/
def cycleTail : Bucket.Row 3 := ![[1], [0,2], []]
#guard (Search.kahn cycleTail).2 == [0,1,2]

/- A directed fan has a short route from the center and a long route back. -/
def fanCycle : Bucket.Row 4 := ![[1,2,3], [2], [3], [0]]
#guard (Search.distance fanCycle 0 3 == 1) && (Search.distance fanCycle 1 0 == 3)

/- A disconnected negative cycle can escape a single-source test. -/
def remoteCycle : Closure.Input 3 := fun a b =>
  if a = 1 ∧ b = 2 then some (-2) else if a = 2 ∧ b = 1 then some 1 else none
#guard List.ofFn (Closure.bellmanFord remoteCycle 0) == [.val 0, .inf, .inf]
#guard List.ofFn (Closure.bellmanFord remoteCycle 1) == [.inf, .neg, .neg]
#guard (AllPairs.johnson remoteCycle).value.isNone

namespace QueueCase
open QueuePaths QueuePaths.Node

/-- Vertex order in the topological sort is 0, 3, 2, 1, then the hub. -/
def edges : Node → Row
  | chain 0 => [(hub,13),(chain 1,9),(chain 2,5),(chain 3,1)]
  | chain 1 => [(hub,3)]
  | chain 2 => [(hub,6),(chain 1,1)]
  | chain 3 => [(hub,9),(chain 2,1)]
  | _ => []

/-- A hub improvement and a fresh insertion in the FIFO are separate events. -/
def log : ℕ → Labels → Queue → List (ℕ × Bool)
  | 0, _, _ => []
  | _+1, _, [] => []
  | k+1, d, x::q =>
    let (e,t) := QueuePaths.relax (d x) (edges x) d q
    let rest := log k e t
    if e hub < d hub then (e hub, decide (hub ∉ q)) :: rest else rest

def init : Labels := fun x => if x = chain 0 then 0 else 100
def events := log 15 init [chain 0]
#guard events.map Prod.fst == [13,12,11,10,9,8,6]
#guard (events.filter Prod.snd).map Prod.fst == [13,12,9,6]
end QueueCase

/- Tied optima survive deletion of any one edge. The strict runner-up costs more. -/
def ties : EdgeArray 4 5 where
  x := ![0,1,2,0,1]
  y := ![1,2,0,3,3]
  w := ![1,1,1,2,2]

def answers := (Spanning.solve ties).value.map fun (a,b) =>
  (Spanning.weight ties a,b.map (Spanning.weight ties))
#guard answers == some (4,some 5)

def withoutEdge (e : Fin 5) : EdgeArray 4 4 where
  x := ties.x ∘ e.succAbove
  y := ties.y ∘ e.succAbove
  w := ties.w ∘ e.succAbove

#guard (List.finRange 5).all fun e =>
  let g := withoutEdge e
  ((Spanning.solve g).value.map fun p => Spanning.weight g p.1) == some 4

/- Condition the Bloom filter queries on the inserted key's addresses. -/
def bitPairs := [![false,false], ![false,true], ![true,false], ![true,true]]
def occupied (a : Fin 2 → Bool) (b : Bool) := (a 0 == b || a 1 == b)
def hits := bitPairs.map fun a =>
  (bitPairs.filter fun x => (Bloom.query (occupied a) 2 x).value).length
#guard hits == [1,4,4,1]

/- Capping at the second maximum forces a split in every internal interval. -/
def extremes := Beats.build (fun i => i % 2) 3 0
#guard (Beats.run 0 3 extremes.value 0 8).cost == 7

/- The value tree gives every pair the correct bottleneck. Cutting its middle
edge partitions the original graph across four unit edges. -/
open CutValues
def complete4 : Flow.Mat 4 := fun i j => if i = j then 0 else 1
def path4 : Links 4 → Bool
  | .link (.vertex a) (.link (.vertex b) (.link (.vertex c) (.vertex d) w₂) w₁) w₀ =>
    a == 0 && b == 1 && c == 2 && d == 3 && w₀ == 3 && w₁ == 3 && w₂ == 3
  | _ => false
#guard path4 (CutValues.allPairs complete4 0).tree
#guard Flow.cut complete4 (fun i => decide (i.val < 2)) == 4

/- Equal rotations allow the inverse permutation to have short cycles. -/
#guard (BurrowsWheeler.inverse [2,2,1,1] 0).value == [1,2,1,2]
#guard (BurrowsWheeler.inverse [2,2,1,1] 2).value == [2,1,2,1]

/- ABC has the optimal length and occurs in both orientations. -/
def acbac := "ACBAC".toList
def abc := "ABC".toList
#guard decide (abc.Sublist acbac) && decide (abc.Sublist acbac.reverse) && abc != abc.reverse
#guard (Grid.lcs acbac acbac.reverse).value == "CAC".toList
#guard (Hirschberg.solveLCS acbac acbac.reverse).out == "CAC".toList
#guard (Palindrome.longestSubsequence acbac).value == "ACA".toList
#guard (Palindrome.shortestSupersequence acbac).value == "CABCBAC".toList

/- Permuting the chosen coins changes the ordered count. -/
#guard (Change.ordered [2,3,5] 9).value == 8
#guard (Change.unordered [2,3,5] 9).value == 3

/- A point interval can share a finish or a start with a positive-length job. -/
def byFinish (xs : List (ℕ × ℕ)) :=
  (Scheduling.greedy Prod.fst Prod.snd 0 xs).value.length
def byStart (xs : List (ℕ × ℕ)) :=
  (Scheduling.solve Prod.fst Prod.snd (fun _ => 1) xs).value.1

#guard byFinish [(1,1),(0,1)] == 1 && byFinish [(0,1),(1,1)] == 2
#guard byStart [(0,1),(0,0)] == 1 && byStart [(0,0),(0,1)] == 2

/- FirstFit.pack visits an ascending list from the right. A larger bin or
a smaller item can increase the number of bins. -/
def sizes := [5,5,5,6,8,8,8,8,14,14]
#guard FirstFit.pack 27 sizes == [[5,8,14],[5,8,14],[5,6,8,8]]
#guard FirstFit.pack 28 sizes == [[14,14],[8,8,8],[5,5,6,8],[5]]
#guard (FirstFit.pack 29 sizes).length == 3
#guard (FirstFit.pack 27 [5,5,5,6,8,8,8,8,13,14]).length == 4

/- Monotone row minima can become nonmonotone on a subset of the columns. -/
def monotoneOnly (i j : ℕ) : ℕ :=
  if i < 2 then [0,2,1][j]?.getD 0 else [2,0,1][j]?.getD 0
#guard (MonotoneRows.solve monotoneOnly 3 2).value == [(0,0),(0,0),(1,0)]
#guard (List.range 3).map (Smawk.solve monotoneOnly 3 (Finset.range 3)).1 == [0,0,2]

/- At vertex 1 the move to 2 offers the opponent a loss but allows a loop. -/
def trapGame : Retrograde.Edges 3 := [(1,2),(2,1),(1,0)]
def strategy := (Retrograde.strategy trapGame).value
#guard (strategy.1.map Retrograde.Mark.outcome) == #v[.loss,.win,.loss]
#guard strategy.2 1 == some 0

namespace Erasure
open Trie
variable {r : ℕ} {α : Type}

/-- Erasure materializes the whole search path, even on a miss. -/
theorem cleared_cost (t : Tree r α) (w : Key r) :
    (lookup (erase t w).value w).cost = w.length + 1 := by
  unfold erase
  induction w generalizing t with
  | nil => rfl
  | cons i w ih =>
    have paid := ih (child t i)
    simp [Trie.set, Measured.bind, Measured.pay, Measured.tick, link, lookup, child,
      branches] at paid ⊢
    simpa [Nat.add_comm] using paid

def letters : Key 2 := [0,1,1,0]
def emptyTree : Tree 2 ℕ := .empty
def afterErase := (erase emptyTree letters).value
#guard (lookup emptyTree letters).cost == 1
#guard (lookup afterErase letters).cost == 5
#guard (lookup afterErase letters).value.isNone
end Erasure

namespace Windows
open MoGrid

/- Distinct right endpoints force alternation within the second left block. -/
def crowded (b : ℕ) : List Point :=
  (List.range (b*b)).map fun i =>
    (if i+1 < 2*b then 0 else if i%2 = 1 then b else 2*b-1, i+1)

def moves : Point → List Point → ℕ
  | _, [] => 0
  | p, q :: rest => (p.1-q.1) + (q.1-p.1) + moves q rest

def trial (b : ℕ) :=
  let ps := (Mo.schedule b (crowded b).reverse).value
  ps == crowded b && ps.length == b*b &&
    ps.all (fun p => p.1 < p.2 && p.2 ≤ b*b) &&
    moves (b, 2*b) (ps.drop (2*b)) == (b*b-2*b)*(b-1)
#guard [3,4,8,12,16,32,64].all trial
end Windows

/- Uniform subsets place no constraints on their presentation order. -/
def slots (j : ℕ) := [0,1].map (Equiv.swap 2 j)
#guard (List.range 3).map slots == [[2,1],[0,2],[0,1]]
#guard (List.range 3).all fun j =>
  decide ((slots j).toFinset = Reservoir.step 2 j {0,1})

/- Independent draws cover the whole rectangle of columns and thresholds.
Choosing the column by the threshold preserves the marginals. -/
def columns := Alias.prepare [(0,1),(1,3)]
def sample (i j : ℕ) : ℕ :=
  if h : i < columns.size then Alias.draw columns ⟨i,h⟩ j else 2
#guard (List.range 8).map (fun i => sample (i/4) (i%4)) == [0,0,1,1,1,1,1,1]
#guard (List.range 4).map (fun i => sample (i/2) i) == [0,0,1,1]

end Catalogue
