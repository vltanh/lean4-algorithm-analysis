module
public import AlgorithmAnalysis.DynamicProgramming.Attendance
public import AlgorithmAnalysis.DynamicProgramming.Bounded
public import AlgorithmAnalysis.DynamicProgramming.BoundedQueue
public import AlgorithmAnalysis.Sequences.Gondola
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.DynamicProgramming.Attendance
public meta import AlgorithmAnalysis.DynamicProgramming.Bounded
public meta import AlgorithmAnalysis.DynamicProgramming.BoundedQueue
public meta import AlgorithmAnalysis.Sequences.Gondola
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def boats (c : ℕ) : ℕ → List ℕ → ℕ
  | 0,_ | _,[] => 0
  | n+1,x::xs =>
    1 + xs.foldl (fun best y =>
      if x+y ≤ c then min best (boats c n (xs.erase y)) else best) (boats c n xs)

def checkStock : IO Unit := do
  let types : List Bounded.Item := [⟨0,2,3⟩,⟨1,0,3⟩,⟨1,8,0⟩,⟨2,3,4⟩,⟨3,7,1⟩,⟨10,5,2⟩]
  for n in List.range 4 do
    for xs in (List.replicate n types).sections do
      let picks := (xs.map (fun a => List.range (a.limit+1))).sections
      for c in List.range 12 do
        let mut best := 0
        for ks in picks do
          let totals := (ks.zip xs).map fun (k,a) => (k*a.weight,k*a.profit)
          if (totals.map Prod.fst).sum ≤ c then
            best := max best (totals.map Prod.snd).sum
        let q := BoundedQueue.solve xs c
        let cells := n*(c+1)
        unless q.value == best && (Bounded.solve xs c).value == best &&
            q.cost .cell == cells && q.cost .copy ≤ cells && q.cost .test ≤ 2*cells do
          throw (IO.userError s!"bounded stock {xs.map fun a => (a.weight,a.profit,a.limit)} {c}")

def main : IO Unit := do
  checkStock
  for n in List.range 6 do
    for xs in (List.replicate n (List.range 4)).sections do
      for c in [3,4,5,6] do
        let z := Gondola.solve c xs
        unless z.value == boats c n xs && z.cost == n do
          throw (IO.userError s!"two-seat pairing {c} {xs}")
  let choices := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
  for n in List.range 5 do
    for xs in (List.replicate n (List.range choices.length)).sections do
      let js := xs.map (fun i => choices[i]!)
      let z := Attendance.solve Prod.fst Prod.snd js
      let want := (List.range 3).foldl (fun k t =>
        max k ((js.filter (fun j => decide (j.1 ≤ t ∧ t < j.2))).length)) 0
      unless z.value == want && z.cost ≤ 2*n-1 do
        throw (IO.userError s!"interval sweep {js}")
  for i in List.range 8 do
    for j in List.range 6 do
      for c in List.range 11 do
        let mut best := 0
        for u in List.range (i+1) do
          for v in List.range (j+1) do
            if 3*u+2*v ≤ c then best := max best (5*u+4*v)
        unless (Bounded.solve [⟨3,5,i⟩,⟨2,4,j⟩] c).value == best do
          throw (IO.userError s!"bounded packing {i} {j} {c}")
