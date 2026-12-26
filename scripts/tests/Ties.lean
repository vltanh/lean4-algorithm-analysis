module
public import AlgorithmAnalysis.Graphs.Cuts.Certificates.Ties
public meta import AlgorithmAnalysis.Graphs.Cuts.Certificates.Ties
public import Mathlib.Data.List.Permutation
public meta import Mathlib.Data.List.Permutation

@[expose] public section
open Finset AlgorithmAnalysis.Repair AlgorithmAnalysis.Repair.Split

def tag (xs : List Nat) (i : Nat) := xs.getD i 4
def graph? (s r k : Nat) (xs : List Nat) : Option (Shape (s+r+1) s r k) :=
  let vs := range (s+r+1)
  let K := vs.filter fun i => tag xs i < 2
  let F := vs.filter fun i => tag xs i = 2
  let N := vs.filter fun i => tag xs i = 0
  let p := xs.idxOf 3
  if h : K.card = s ∧ F.card = r ∧ N.card = k ∧ N ⊆ K ∧ Disjoint K F ∧
      p ∉ K ∪ F ∧ insert p (K ∪ F) = vs ∧ 1 ≤ k ∧ k+2 ≤ s ∧ 2 ≤ r then
    some ⟨K,F,p,N,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2⟩
  else none

def links (xs : List Nat) (i j : Nat) :=
  let a := tag xs i
  let b := tag xs j
  min a b == 0 || (min a b == 1 && max a b != 3)

def neighbors (xs : List Nat) (i : Nat) :=
  (List.range i).filter fun j => links xs i j

def ma (xs : List Nat) :=
  (List.range xs.length).all fun j =>
    (List.range j).all fun i =>
      decide ((List.range i).countP (links xs j) ≤ (neighbors xs i).length)

def check (s r k : Nat) (xs : List Nat) : Option Nat := do
  let g ← graph? s r k xs
  let n := s+r+1
  let vs := List.range n
  let f := rows g
  let p := keep f k
  guard <| vs.all fun j =>
      (f j == (neighbors xs j).toFinset && p j == ((neighbors xs j).take k).toFinset) &&
      ((List.range j).all fun i => decide (before f j i ≤ (f i).card))
  let cut := fun (q : Nat → List Nat) (m : Nat) =>
    (vs.map fun i => (q i).countP (fun j => m.testBit i != m.testBit j)).sum
  let masks := (List.range (2^n - 2)).map (·+1)
  let split := fun (m : Nat) => vs.all fun i =>
    (m.testBit i == m.testBit g.pin) == (i == g.pin)
  let m₁ := cut (neighbors xs)
  let m₂ := cut (fun i => (neighbors xs i).take k)
  guard <| masks.all fun m =>
    (if split m then m₁ m == k else decide (s ≤ m₁ m)) && decide (k ≤ m₂ m) &&
    ((cross n f (m.testBit)).card == m₁ m) && ((cross n p (m.testBit)).card == m₂ m)
  guard <| (masks.map m₁).min? == some k
  guard <| (masks.map m₂).min? == some k
  guard <| ((masks.filter (! split ·)).map m₁).min? == some s
  guard <| (vs.filter fun i => decide (i ∈ exposed g)).all fun i => m₁ (2^i) == s && m₂ (2^i) == k
  guard <| decide ((exposed g).card ≤ extra n k f (keep f (k+1)))
  return (exposed g).card

def verify (k s r : Nat) :=
  let canonical := List.replicate k 0 ++ List.replicate (s-k) 1 ++ List.replicate r 2 ++ [3]
  let scans := canonical.permutations.eraseDups.filter ma
  let results := (scans.map (check s r k)).eraseDups
  (results, results.length == 2 && results.contains (some r) && results.contains (some (r-1)))

def main : IO Unit := do
  for (k,s,r) in [(1,3,2), (1,3,3), (2,4,2)] do
    let (results,ok) := verify k s r
    unless ok do
      throw (IO.userError s!"Unexpected exposed-set sizes for {k}, {s}, {r}: {results}")
  IO.println "Maximum-adjacency orders and minimum cuts passed"
