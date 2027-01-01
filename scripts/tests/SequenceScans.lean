module
public import AlgorithmAnalysis.Sequences.MonotoneWindow
public meta import AlgorithmAnalysis.Sequences.MonotoneWindow
public import AlgorithmAnalysis.Sequences.Neighbors
public import AlgorithmAnalysis.Sequences.TwoPointers
public import AlgorithmAnalysis.Sequences.Windows
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.Sequences.Neighbors
public meta import AlgorithmAnalysis.Sequences.TwoPointers
public meta import AlgorithmAnalysis.Sequences.Windows
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis

def checkScans (xs : List ℤ) : IO Unit := do
  let n := xs.length
  let smaller := xs.zipIdx.map fun (x,i) => ((xs.zipIdx.take i).filter (·.1 < x)).getLast?
  let spans := xs.zipIdx.map fun (x,i) => 1 + ((xs.take i).reverse.takeWhile (· ≤ x)).length
  let left := Neighbors.nearest xs
  let days := Neighbors.stockSpans xs
  unless left.value == smaller && days.value == spans && left.cost ≤ 2*n-3 && days.cost ≤ 2*n-3 do
    throw (IO.userError s!"stack {xs}")
  for w in [:n+3] do
    let windows := if w == 0 then [] else
      (List.range (n+1-w)).map fun i => (xs.drop i).take w
    let lo := Windows.minima w xs
    let hi := Windows.maxima w xs
    let words := Windows.aggregate (· ++ ·) w (xs.map fun x => [x])
    unless lo.value == windows.map List.min? && hi.value == windows.map List.max? &&
        words.value == windows.map some && lo.cost ≤ 3*n && hi.cost ≤ 3*n && words.cost ≤ 3*n do
      throw (IO.userError s!"windows {xs} {w}")
    let lower := MonotoneWindow.minima w xs
    let upper := MonotoneWindow.maxima w xs
    let cap := MonotoneWindow.limit w n
    unless lower.value == lo.value && upper.value == hi.value &&
        lower.cost .test ≤ cap && upper.cost .test ≤ cap &&
        lower.cost .copy ≤ windows.length && upper.cost .copy ≤ windows.length do
      throw (IO.userError s!"monotone deque {xs} width {w}")

/-- Compute the maximum over all binary lists, independently of the witness generator. -/
def checkPeak (n w : Nat) : IO Unit := do
  let mut high := 0
  let mut low := 0
  for code in [:2^n] do
    let xs := (List.range n).map fun i => (code / 2^i) % 2
    low := max low ((MonotoneWindow.minima w xs).cost .test)
    high := max high ((MonotoneWindow.maxima w xs).cost .test)
  let predicted := MonotoneWindow.limit w n
  unless low == predicted && high == predicted do
    throw (IO.userError s!"deque peak length {n}, width {w}, got {low}/{high}, predicted {predicted}")

def checkSums (xs : List ℤ) : IO Unit := do
  let pairs := xs.sublistsLen 2
  let triples := xs.sublistsLen 3
  for k in [:13] do
    let t := Int.ofNat k - 6
    let p := TwoPointers.pairSum t xs
    let q := TwoPointers.threeSum t xs
    let first := pairs.filter (·.sum == t)
    let second := triples.filter (·.sum == t)
    unless p.cost ≤ xs.length-1 && q.cost ≤ (xs.length-1).choose 2 &&
        (match p.value with
         | none => first.isEmpty && p.cost == xs.length-1
         | some (a,b) => first.contains [a,b]) &&
        (match q.value with
         | none => second.isEmpty && q.cost == (xs.length-1).choose 2
         | some (a,b,c) => second.contains [a,b,c]) do
      throw (IO.userError s!"sums {xs} {t}")

def main : IO Unit := do
  for n in [:8] do
    for code in [:3^n] do
      let xs := (List.range n).map fun i => Int.ofNat ((code / 3^i) % 3) - 1
      checkScans xs
      if xs == xs.mergeSort then checkSums xs
  for n in [:10] do
    for w in [:n+3] do checkPeak n w
  checkScans (List.range 33 |>.map Int.ofNat)
  checkScans (List.range 33 |>.reverse.map Int.ofNat)
  checkSums [-15,-4,-1,0,2,2,4,8,20]
