module
public import AlgorithmAnalysis.DataStructures.FrequencyVersions
public import AlgorithmAnalysis.DataStructures.SlidingMedian
public import AlgorithmAnalysis.DataStructures.Wavelet
public import AlgorithmAnalysis.DataStructures.LiChaoVisits
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.DataStructures.FrequencyVersions
public meta import AlgorithmAnalysis.DataStructures.SlidingMedian
public meta import AlgorithmAnalysis.DataStructures.Wavelet
public meta import AlgorithmAnalysis.DataStructures.LiChaoVisits
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def rotations (skip : ℕ) : ℕ → List ℕ → List ℕ
  | 0,_ => []
  | m+1,xs =>
    let j := skip % (m+1)
    xs[j]! :: rotations skip m (xs.drop (j+1) ++ xs.take j)

def checkSales (xs : List ℕ) : IO Unit := do
  let mut tree := (LiveRanks.inventory 4 xs).value
  let mut left := xs
  for bid in [1,0,1,0,4,8,2,2,0] do
    let want := (left.filter (· ≤ bid)).max?
    let z := LiveRanks.sell 4 tree bid
    unless z.value.1 == want && z.cost ≤ RankCarry.pop (min 4 (bid+1)) + 2 * Fenwick.bits 4 do
      throw (IO.userError s!"sale {xs} {left} {bid}")
    tree := z.value.2
    if let some p := want then left := left.erase p
  let sorted := xs.mergeSort
  for rs in [[0,1,0,2,1,0],[3,7,4,2,0],[6,0,5,1,3,2]] do
    let got := LiveRanks.removals 4 (LiveRanks.inventory 4 xs).value rs
    unless got.value == LiveRanks.listRemovals sorted rs &&
        got.cost ≤ rs.length * (2 * Fenwick.bits 4) do
      throw (IO.userError s!"removals {xs} {rs}")

def checkSelection (xs : List ℕ) (h : ℕ) : IO Unit := do
  let a := Wavelet.build h xs
  let b := FrequencyVersions.build h xs
  unless a.cost == h*xs.length && b.cost == xs.length*(h+1) do
    throw (IO.userError s!"selection build {h} {xs}")
  for i in [:xs.length] do
    for j in [i+1:xs.length+1] do
      let want := ((xs.take j).drop i).mergeSort
      for k in [:want.length] do
        let w := Wavelet.query a.value h i j k
        let p := FrequencyVersions.query b.value h i j k
        unless w.value == want[k]! && p.value == want[k]! && w.cost == h && p.cost == h do
          throw (IO.userError s!"selection {h} {xs} {i} {j} {k}")

def checkMedian (xs : List ℕ) : IO Unit := do
  for w in [:xs.length+2] do
    let got := SlidingMedian.slide 4 w xs
    if w == 0 || xs.length < w then
      unless got.value.isEmpty do throw (IO.userError s!"width {xs} {w}")
    else
      unless got.value.length == xs.length+1-w &&
          got.cost ≤ (2*w+2+6*(xs.length-w))*Fenwick.bits 4 do
        throw (IO.userError s!"window bound {xs} {w}")
      for i in [:got.value.length] do
        let ys := ((xs.drop i).take w).mergeSort
        let m := ys[(w-1)/2]!
        let d := ys.foldl (fun c a => c+(a-m)+(m-a)) 0
        unless got.value[i]! == (m,Int.ofNat d) do
          throw (IO.userError s!"median {xs} {w} {i}")

def main : IO Unit := do
  for h in [:7] do
    for n in [:20] do
      let tree := LiChao.build (-2) h (List.replicate n ⟨1,-2⟩)
      unless (LiChao.query (-2) (-2) 0 h tree.value).cost == min n (h+1) do
        throw (IO.userError s!"envelope depth {n} {h}")
  for n in [:19] do
    for step in [:24] do
      let z := LiveRanks.josephus n step
      unless z.value == rotations step n (List.range n) && z.cost ≤ n*(2*Fenwick.bits n) do
        throw (IO.userError s!"Josephus {n} {step}")
  for n in [:7] do
    checkSelection (List.replicate n 0) 0
    checkSelection (List.replicate n 7) 3
    for xs in (List.replicate n (List.range 3)).sections do
      checkSales xs
      checkSelection xs 2
      checkMedian xs
