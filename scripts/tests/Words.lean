module
public import AlgorithmAnalysis.DataStructures.Trie
public import AlgorithmAnalysis.Sequences.Coding.RunLength
public import AlgorithmAnalysis.Sequences.Substring
public meta import AlgorithmAnalysis.DataStructures.Trie
public meta import AlgorithmAnalysis.Sequences.Coding.RunLength
public meta import AlgorithmAnalysis.Sequences.Substring

@[expose] public section
open AlgorithmAnalysis

def words (maxLength : Nat) : List (List (Fin 2)) :=
  (List.range (maxLength + 1)).flatMap fun n =>
    (List.range (2 ^ n)).map fun code =>
      (List.range n).map fun i => ⟨(code / 2^i) % 2, by omega⟩

def checkTrie (tree : Trie.Tree 2 Nat) (entries : List (Trie.Key 2 × Nat)) : IO Unit := do
  for q in words 6 do
    let binding := entries.lookup q
    let naive := ((List.range (q.length + 1)).reverse.map (q.take ·)).findSome? fun pre =>
      (entries.lookup pre).map (pre, ·)
    let found := Trie.lookup tree q
    let best := Trie.longest tree q
    unless found.value == binding && best.value == naive && found.cost ≤ q.length + 1 &&
        best.cost ≤ q.length + 1 do throw (IO.userError s!"trie {q} {entries}")

def main : IO Unit := do
  let mut tree : Trie.Tree 2 Nat := .empty
  let mut entries : List (Trie.Key 2 × Nat) := []
  checkTrie tree entries
  for (w,i) in (words 4 ++ (words 3).reverse).zipIdx do
    let put := Trie.insert tree w i
    unless put.cost == w.length + 1 do throw (IO.userError "insertion cost")
    tree := put.value
    entries := (w,i) :: entries
    checkTrie tree entries
  for w in words 5 do
    let clear := Trie.erase tree w
    unless clear.cost == w.length + 1 do throw (IO.userError "erasure cost")
    tree := clear.value
    entries := entries.filter (·.1 != w)
    checkTrie tree entries
  for txt in words 7 do
    let runs := RunLength.encode txt
    let got := RunLength.decode runs.value
    unless got.value == txt && got.cost == txt.length && runs.cost == txt.length - 1 &&
        runs.value.all (·.2 > 0) && (runs.value.zip (runs.value.drop 1)).all (fun (a,b) => a.1 != b.1) do
      throw (IO.userError s!"runs {txt}")
    for pat in words 5 do
      let first := (List.range (txt.length+1)).find? fun i => pat.isPrefixOf (txt.drop i)
      let naive := Substring.naive pat.toArray txt.toArray
      let bm := Substring.boyerMoore pat.toArray txt.toArray
      let budget := (txt.length+1-pat.length)*pat.length
      unless naive.value == first && bm.value == first &&
          naive.cost ≤ budget && bm.cost ≤ budget do
        throw (IO.userError s!"first occurrence {pat} {txt}")
  let p := (Trie.bytes "cat").toArray
  let t := (Trie.bytes "hello world").toArray
  unless (Substring.boyerMoore p t).cost == 3 do throw (IO.userError "whole-window skips")
