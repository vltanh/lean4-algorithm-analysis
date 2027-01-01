module
public import AlgorithmAnalysis.DynamicProgramming.Palindrome
public import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public import AlgorithmAnalysis.DynamicProgramming.Removal
public import Mathlib.Data.List.Sublists
public meta import AlgorithmAnalysis.DynamicProgramming.Palindrome
public meta import AlgorithmAnalysis.DynamicProgramming.CommonSubstring
public meta import AlgorithmAnalysis.DynamicProgramming.Removal
public meta import Mathlib.Data.List.Sublists

@[expose] public section
open AlgorithmAnalysis

def words (n : Nat) : List (List Bool) :=
  (List.range (n+1)).flatMap fun k => (List.range (2^k)).map fun code =>
    (List.range k).map fun i => code.testBit i

def contains (xs ys : List Bool) := xs.tails.any (ys.isPrefixOf ·)

def minimax : Nat → Bool → List Int → Int
  | 0, _, _ | _, _, [] => 0
  | n+1, player, a :: xs =>
    let front := minimax n (!player) xs
    let back := minimax n (!player) (a :: xs).dropLast
    if player then max (a + front) ((a :: xs).getLastD 0 + back)
    else min front back

def main : IO Unit := do
  let mirrors := (words 7).flatMap fun w =>
    [w ++ w.reverse, w ++ true :: w.reverse, w ++ false :: w.reverse]
  for xs in words 7 do
    let short := Palindrome.longestSubsequence xs
    let long := Palindrome.shortestSupersequence xs
    let best := ((xs.sublists.filter fun l => l == l.reverse).map List.length).max?
    let least := ((mirrors.filter (xs.isSublist ·)).map List.length).min?
    unless short.value == short.value.reverse && long.value == long.value.reverse &&
        short.value.isSublist xs && xs.isSublist long.value &&
        some short.value.length == best && some long.value.length == least &&
        short.cost == xs.length.choose 2 && long.cost == short.cost do
      throw (IO.userError s!"palindrome {xs}")
  for xs in words 5 do
    let blocks := xs.tails.flatMap List.inits
    for ys in words 5 do
      let best := ((blocks.filter (contains ys)).map List.length).max?
      let ans := CommonSubstring.solve xs ys
      unless contains xs ans.value && contains ys ans.value && best == some ans.value.length &&
          ans.cost == xs.length * ys.length do throw (IO.userError s!"substring {xs} {ys}")
  for n in [:8] do
    for mask in [:3^n] do
      let xs := (List.range n).map fun i => Int.ofNat (mask / 3^i % 3) * 3 - 2
      let got := Removal.score xs
      unless got.value == minimax n true xs && got.cost == n.choose 2 do
        throw (IO.userError s!"removal {xs}")
