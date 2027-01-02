module
public import AlgorithmAnalysis.DataStructures.Beats
public import AlgorithmAnalysis.DataStructures.ImplicitTreap
public import AlgorithmAnalysis.DataStructures.SquareBlocks
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.DataStructures.Beats
public meta import AlgorithmAnalysis.DataStructures.ImplicitTreap
public meta import AlgorithmAnalysis.DataStructures.SquareBlocks
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def checkBlocks (n w : ℕ) : IO Unit := do
  let mut xs := (List.range n).map fun i => 3 - (i%7 : ℕ) * (2 : ℤ)
  let index := SquareBlocks.build w xs.toArray
  unless index.cost == n/w*w do throw (IO.userError s!"blocks build {n} {w}")
  let mut a := index.value
  for k in [:n] do
    let delta := (k : ℤ) - 3
    let z := SquareBlocks.add w a k delta
    unless z.cost == (if k/w < n/w then 2 else 1) do
      throw (IO.userError s!"blocks add {n} {w} {k}")
    a := z.value
    xs := xs.set k (xs[k]! + delta)
  for i in [:n+1] do
    for j in [i:n+1] do
      let q := SquareBlocks.query w a i j
      unless q.value == ((xs.take j).drop i).sum && q.cost ≤ 2*(w-1)+n/w do
        throw (IO.userError s!"blocks query {n} {w} {i} {j}")

def checkTreap (ps : List ℕ) : IO Unit := do
  let n := ps.length
  let mut xs := (List.range n).map fun i => (i : ℤ) - 2
  let z := ImplicitTreap.build (ps.zip xs)
  unless z.cost ≤ n*(n-1)/2 && ImplicitTreap.values z.value == xs do
    throw (IO.userError s!"treap build {ps}")
  let mut t := z.value
  for i in [:n+2] do
    for j in [i:n+2] do
      let h := ImplicitTreap.height t
      let q := ImplicitTreap.rangeSum t i j
      let m := (xs.take j).drop i
      unless q.value == m.sum && q.cost ≤ 2*h do
        throw (IO.userError s!"treap query {ps} {xs} {i} {j}")
      let r := ImplicitTreap.reverseRange t i j
      xs := xs.take i ++ m.reverse ++ xs.drop j
      unless r.cost ≤ 7*h && ImplicitTreap.values r.value == xs &&
          ImplicitTreap.total r.value == xs.sum && ImplicitTreap.count r.value == n do
        throw (IO.userError s!"treap reverse {ps} {xs} {i} {j}")
      t := r.value

def checkBeats (h : ℕ) (xs : List ℕ) (qs : List Beats.Request) : IO Unit := do
  let t := Beats.build (fun i => xs[i]!) h 0
  let mut curr := t.value
  let mut ref := xs
  let mut sums := #[]
  let mut cost := 0
  for q in qs do
    let i := q.first
    let j := q.past
    let before := ((ref.take j).drop i).sum
    let y := Beats.rangeSum h curr i j
    let z := Beats.run q.cap h curr i j
    unless y.value == before && y.cost ≤ 2*h-1 && z.value.2 == before && z.cost ≤ xs.length-1 do
      throw (IO.userError s!"beats query {xs} {ref} {i} {j} {q.cap}")
    ref := (List.range xs.length).map fun k =>
      if i ≤ k ∧ k < j then min q.cap ref[k]! else ref[k]!
    curr := z.value.1
    let s := Beats.info curr
    let peak := ref.max?.getD 0
    let second := ((ref.filter (· < peak)).max?.map (· + 1)).getD 0
    unless s.total == ref.sum && s.peak == peak && s.next == second &&
        s.times == ref.count peak do
      throw (IO.userError s!"beats summary {xs} {ref} {i} {j} {q.cap}")
    sums := sums.push before
    cost := cost + z.cost
  let batch := Beats.batch h t.value qs
  unless t.cost == xs.length-1 && batch.value.2 == sums.toList && batch.cost == cost &&
      cost + Beats.potential h ref ≤ Beats.potential h xs + qs.length*(2*(2*h-1)) do
    throw (IO.userError s!"beats batch {xs} {ref}")
  for i in [:xs.length] do
    unless (Beats.rangeSum h batch.value.1 i (i+1)).value == ref[i]! do
      throw (IO.userError s!"beats pending cap {xs} {ref} {i}")

def main : IO Unit := do
  for n in [:29] do
    for w in [1:10] do checkBlocks n w
    checkTreap (List.range n)
  for n in [:6] do
    for ps in (List.replicate n (List.range 3)).sections do checkTreap ps
  for r in [:15] do
    let n := r*(r+1)+r
    let blocks := SquareBlocks.build (r+1) (Array.replicate n 0)
    unless (SquareBlocks.query (r+1) blocks.value (min n 1) n).cost == 3*r-1 do
      throw (IO.userError s!"square root {r}")
  for h in [:8] do
    let n := 2^h
    let t := Beats.build (· % 2) h 0
    unless (Beats.run 0 h t.value 0 n).cost == n-1 do
      throw (IO.userError s!"beats sharp {h}")
    for s in [:9] do
      let xs := (List.range n).map fun i => (i*(i+s)+3*s)%31
      let qs := (List.range 48).map fun i =>
        Beats.Request.mk ((47-i+s)%28) ((i*13+s)%(n+2)) ((i*7+s*s)%(n+3))
      checkBeats h xs qs
  for xs in (List.replicate 4 (List.range 4)).sections do
    for i in [:6] do
      for j in [i:6] do
        checkBeats 2 xs [⟨2,i,j⟩,⟨1,0,4⟩,⟨0,1,3⟩,⟨5,0,5⟩]
