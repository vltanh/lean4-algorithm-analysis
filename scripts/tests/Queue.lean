module
public import AlgorithmAnalysis.DataStructures.Deque
public meta import AlgorithmAnalysis.DataStructures.Deque
public import AlgorithmAnalysis.DataStructures.Queue
public meta import AlgorithmAnalysis.DataStructures.Queue

@[expose] public section
open AlgorithmAnalysis

def opLists : Nat → List (List (Queue.Op Bool))
  | 0 => [[]]
  | k+1 => (opLists k).flatMap fun l => [.pop,.push false,.push true].map fun a => a::l

def isBurst (ops : List (Queue.Op Bool)) := match ops.reverse with
  | .pop :: rest => rest.all fun op => match op with | .push _ => true | _ => false
  | _ => false

def checkQueue (s : Queue.State Bool) (ops : List (Queue.Op Bool)) : IO Unit := do
  let z := Measured.fold Queue.step s ops
  let expected := ops.foldl Queue.reference (Queue.view s)
  unless Queue.view z.value == expected &&
      z.cost + z.value.back.length == s.back.length + (ops.map Queue.charge).sum do
    throw <| IO.userError s!"queue from {reprStr s} on {reprStr ops}"
  let got := Queue.run ops
  let ref := ops.foldl Queue.reference ([],[])
  unless got.value == (ref.1,ref.2.reverse) && got.cost ≤ 2 * ops.length - 1 &&
      (ops.length < 2 || ((got.cost == 2 * ops.length - 1) == isBurst ops)) do
    throw <| IO.userError s!"run {reprStr ops}"

def bits (k width : Nat) := (List.range width).map (Nat.testBit k)

def compareCounter (k n : Nat) : IO Unit := do
  let bs := bits k 6
  let z := BinaryCounter.run bs n
  let final := k+n
  let want := bits final 11
  let mut cost := 0
  for i in [k:final] do
    for j in List.range 11 do
      if i.testBit j != (i+1).testBit j then
        cost := cost+1
  unless BinaryCounter.value z.value == final && BinaryCounter.popcount z.value == want.count true &&
      z.cost == cost && z.cost + BinaryCounter.popcount z.value == BinaryCounter.popcount bs + 2*n do
    throw <| IO.userError s!"counter {k} {n}"
  if k == 0 then
    let r := BinaryCounter.run [] n
    unless r.cost == cost && (n == 0 || ((r.cost == 2*n-1) == (want.count true == 1))) do
      throw <| IO.userError s!"endpoint {n}"

def checkDeque (n : Nat) : IO Unit := do
  let ops := List.range n
  for code in [:4^n] do
    let edits : List (Deque.Op Bool) := ops.map fun i =>
      match (code / 4^i) % 4 with
      | 0 => .add false
      | 1 => .add true
      | 2 => .removeFront
      | _ => .removeBack
    let result := Deque.run Deque.empty edits
    let q := result.value
    let model := edits.foldl Deque.edit []
    unless q.entries == model && q.front == model.head? && q.back == model.getLast? &&
        q.data.size ≤ 2 * model.length && result.cost + q.first ≤ (edits.map Deque.credit).sum do
      throw (IO.userError s!"deque {code} of length {n}")

def checks : IO Unit := do
  for len in List.range 8 do checkDeque len
  for len in List.range 8 do
    for ops in opLists len do
      checkQueue ⟨[],[],[]⟩ ops
      checkQueue ⟨[],[false,true,false],[none]⟩ ops
      checkQueue ⟨[true,false],[true],[some false]⟩ ops
  for k in List.range 64 do
    for n in List.range 70 do
      compareCounter k n
  for n in List.range 11 do
    compareCounter 0 (2^n)
  IO.println "Queue and counter checks passed"

def main : IO Unit := do
  checks
