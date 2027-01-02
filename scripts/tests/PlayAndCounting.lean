module
public import AlgorithmAnalysis.Advanced.GameOutcomes
public import AlgorithmAnalysis.DynamicProgramming.Candies
public import AlgorithmAnalysis.DynamicProgramming.Digits
public import AlgorithmAnalysis.DynamicProgramming.Grundy
public import Mathlib.Data.List.Sublists
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.Advanced.GameOutcomes
public meta import AlgorithmAnalysis.DynamicProgramming.Candies
public meta import AlgorithmAnalysis.DynamicProgramming.Digits
public meta import AlgorithmAnalysis.DynamicProgramming.Grundy
public meta import Mathlib.Data.List.Sublists
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def possible : List ℕ → List ℕ
  | [] => [0]
  | b::bs =>
    let tail := possible bs
    (List.range (b+1)).flatMap fun i => tail.map (i+·)

def decimal : IO Unit := do
  let m : Digits.Machine 2 :=
    ⟨fun s d => if d = 0 then 1 else s,fun s => s == 0⟩
  for u in List.range 112 do
    for l in [0,1,9,10,30,99,100,u+1] do
      let expected := ((List.range (u+1)).filter fun i =>
        decide (l ≤ i) && !(toString i).contains '0').length
      unless (Digits.interval m 10 0 l u).value == expected do
        throw (IO.userError s!"integer interval {l} {u}")

namespace Games
open Retrograde

/-- Simultaneous rounds from an undecided board. An empty list of
options makes the universal test true on the first pass. -/
def outcomes {n : ℕ} (es : Edges n) : ℕ → Vector Outcome n
  | 0 => Vector.replicate n .draw
  | r+1 =>
    let t := outcomes es r
    Vector.ofFn fun x =>
      let moves := es.filter (fun e => e.1 == x)
      if moves.any (fun e => t[e.2] == .loss) then .win
      else if moves.all (fun e => t[e.2] == .win) then .loss
      else .draw

def legal {n : ℕ} (es : Edges n) (ref : Vector Outcome n)
    (t : Labels n) (p : Policy n) (x : Fin n) : Bool :=
  match ref[x],p x with
  | .win, some y => es.contains (x,y) && ref[y] == .loss && t[x].time < t[y].time
  | .draw, some y => es.contains (x,y) && ref[y] == .draw
  | .loss, none => es.all fun e => e.1 != x ||
      (ref[e.2] == .win && t[x].time < t[e.2].time)
  | _,_ => false

def check {n : ℕ} (es : Edges n) : IO Unit := do
  let ref := outcomes es n
  let z := strategy es
  let (t,p) := z.value
  let d := es.countP fun e => ref[e.2] == .draw
  unless t.map Mark.outcome == ref && z.cost + d == n + 4 * es.length do
    throw (IO.userError s!"game {n} {es}")
  for x in List.finRange n do
    unless legal es ref t p x do throw (IO.userError s!"move from {x} in {es}")

def boards : IO Unit := do
  for n in List.range 4 do
    let vs := List.finRange n
    for es in (vs.product vs).sublists do
      check es
      check es.reverse
      check (es ++ es.reverse)
  for n in List.range 18 do
    let chain := (List.finRange n).zip (List.finRange n).reverse
    let path := (List.finRange n).zip ((List.finRange n).drop 1)
    check path
    check (chain ++ path)

end Games

def main : IO Unit := do
  Games.boards
  for n in List.range 6 do
    for xs in (List.replicate n (List.range 3)).sections do
      let sums := possible xs
      for w in List.range 7 do
        let row := (Candies.modular 5 w xs).value
        let want : ℤ := sums.count w
        unless (Candies.count w xs).value == want && RangeSums.readArray row w == want%5 do
          throw (IO.userError s!"composition {xs} {w}")
      let z := Grundy.strategy xs
      let options := (List.range xs.length).flatMap fun i =>
        (List.range (xs[i]?.getD 0)).map fun j => xs.set i j
      let targets := options.filter (fun ys => (Grundy.nim ys).value == 0)
      match z.value with
      | none => unless targets.isEmpty do throw (IO.userError s!"missed move {xs}")
      | some ys => unless targets.contains ys do throw (IO.userError s!"bad move {xs}")
  decimal
