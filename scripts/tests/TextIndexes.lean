module
public import AlgorithmAnalysis.Advanced.PrefixOrder
public import AlgorithmAnalysis.Advanced.SuffixTable
public import AlgorithmAnalysis.DynamicProgramming.RequiredPattern
public import AlgorithmAnalysis.Sequences.BurrowsWheeler
public import AlgorithmAnalysis.Sequences.Duval
public import AlgorithmAnalysis.Sequences.Manacher
public import AlgorithmAnalysis.Sequences.PalindromeIndex
public import AlgorithmAnalysis.Sequences.PalindromicTree
public import AlgorithmAnalysis.Sequences.SuffixAutomaton
public import Batteries.Data.List.Basic
public meta import AlgorithmAnalysis.Advanced.PrefixOrder
public meta import AlgorithmAnalysis.Advanced.SuffixTable
public meta import AlgorithmAnalysis.DynamicProgramming.RequiredPattern
public meta import AlgorithmAnalysis.Sequences.BurrowsWheeler
public meta import AlgorithmAnalysis.Sequences.Duval
public meta import AlgorithmAnalysis.Sequences.Manacher
public meta import AlgorithmAnalysis.Sequences.PalindromeIndex
public meta import AlgorithmAnalysis.Sequences.PalindromicTree
public meta import AlgorithmAnalysis.Sequences.SuffixAutomaton
public meta import Batteries.Data.List.Basic

@[expose] public section
open AlgorithmAnalysis

def ranks : IO Unit := do
  let words := ((List.replicate 3 (List.range 2)).sections.mergeSort).toArray
  let a := ((List.range 7).map fun i => Kasai.lcp words[i]! words[i+1]!).toArray
  let t := (SparseTable.build min a).value
  for i in List.range 8 do
    for j in List.range 8 do
      for m in List.range 4 do
        for n in List.range 4 do
          let z := PrefixOrder.compareLE t i j m n
          let expected := if i < j ∧ n < m ∨ j < i ∧ m ≤ n then 1 else 0
          unless z.value == decide (words[i]!.take m ≤ words[j]!.take n) && z.cost == expected do
            throw (IO.userError s!"prefix ranks {i} {j} {m} {n}")

def palindromes : IO Unit := do
  for n in List.range 9 do
    for xs in (List.replicate n (List.range 2)).sections do
      let z := Manacher.longest xs.toArray
      let t := (Manacher.both xs.toArray).value
      let mut best := 0
      let mut start := 0
      for l in List.range (n+1) do
        for k in List.range (n-l+1) do
          let ys := (xs.drop l).take k
          let yes := ys == ys.reverse
          if yes && best < k then
            best := k
            start := l
          let a := if k%2 == 0 then t.1 else t.2
          unless yes == decide (k/2 ≤ a[l+k/2]?.getD 0) do
            throw (IO.userError s!"palindrome radius {xs} {l} {k}")
      unless z.value.start == start && z.value.length == best && z.cost ≤ Manacher.worst n do
        throw (IO.userError s!"longest palindrome {xs}")
  for n in List.range 100 do
    unless (Manacher.longest (Manacher.witness n)).cost == Manacher.worst n do
      throw (IO.userError s!"comparison maximum {n}")

def suffixes : IO Unit := do
  for n in List.range 6 do
    for w in (List.replicate n (List.range 2)).sections do
      let t := SuffixTable.build w
      unless t.cost .symbol ≤ 2*n && t.cost .suffix ≤ Frequency.sortBudget (n+1) do
        throw (IO.userError s!"suffix construction {w}")
      for i in List.range (n+2) do
        for j in List.range (n+2) do
          for a in List.range (n+2) do
            for b in List.range (n+2) do
              let z := SuffixTable.compare t.value i j a b
              unless z.cost ≤ 1 && z.value == decide ((w.drop i).take a ≤ (w.drop j).take b) do
                throw (IO.userError s!"substring order {w} {i} {j} {a} {b}")

def edits : IO Unit := do
  for n in List.range 7 do
    for w in (List.replicate n ([0,1] : List (Fin 2))).sections do
      let t := (PalindromeIndex.build w).value
      for k in List.range (n+1) do
        let u := PalindromeIndex.replace t k (1 : Fin 2)
        unless u.cost == (if k < n then Nat.clog 2 n else 0) do
          throw (IO.userError s!"edit cost {w} {k}")
        for i in List.range (n+2) do
          for j in List.range (n+2) do
            let xs := ((w.set k 1).take j).drop i
            let z := PalindromeIndex.query u.value i j
            unless z.value == (xs == xs.reverse) && z.cost ≤ 2 * Nat.clog 2 n - 1 do
              throw (IO.userError s!"palindrome after edit {w} {k} {i} {j}")

def required : IO Unit := do
  for b in List.range 4 do
    for d in List.range 6 do
      let words := (List.replicate d (List.range b)).sections
      for n in List.range 5 do
        for p in (List.replicate n (List.range 2)).sections do
          let want := (words.filter fun w => decide (p <:+: w)).length
          let z := RequiredPattern.count p b d
          unless z.value == want && z.cost .transition == d*((n+1)*b) &&
              z.cost .comparison ≤ 2*(n-1) + n*b do
            throw (IO.userError s!"required substring {p} {b} {d}")

def rotations : IO Unit := do
  for n in List.range 8 do
    for w in (List.replicate n [1,2,3]).sections do
      let marked := 0::w
      let t := (List.range (n+1)).map fun k => marked.drop k ++ marked.take k
      let l := t.mergeSort.map fun u => u.getLast?.getD 0
      unless BurrowsWheeler.unmark l == w do
        throw (IO.userError s!"terminated word {w}")
      let (column,i) := BurrowsWheeler.transform w
      let z := BurrowsWheeler.inverse column i
      unless z.value == w && z.cost .read == n && z.cost .comparison ≤ Frequency.sortBudget n do
        throw (IO.userError s!"inverse transform {w}")

def automata : IO Unit := do
  for n in List.range 8 do
    for w in (List.replicate n (List.finRange 2)).sections do
      let t := SuffixAutomaton.build w
      let substrings := (List.range n).flatMap fun i =>
        (List.range (n-i)).map fun k => (w.drop i).take (k+1)
      unless SuffixAutomaton.distinct t.value == substrings.eraseDups.length &&
          t.cost == (t.value.nodes.size-1)*2 && t.cost ≤ (2*n+1)*2 do
        throw (IO.userError s!"distinct substrings {w}")
      for k in List.range 6 do
        for p in (List.replicate k (List.finRange 2)).sections do
          let z := SuffixAutomaton.matchWord t.value p
          unless z.value == (decide (p <:+ w),decide (p <:+: w)) && z.cost == k do
            throw (IO.userError s!"suffix automaton {w} {p}")

def trees : IO Unit := do
  for n in List.range 10 do
    for w in (List.replicate n [0,1]).sections do
      let z := PalindromicTree.build w
      let lengths := PalindromicTree.lengths w
      let expected := (List.range n).map fun i =>
        ((w.take (i+1)).tails.find? (fun p => p == p.reverse)).getD [] |>.length
      unless lengths.value == expected && lengths.cost == z.cost do
        throw (IO.userError s!"longest suffixes {w}")
      let ps := w.tails.flatMap fun s =>
        s.inits.filter fun p => p != [] && p == p.reverse
      let names := PalindromicTree.names z.value.nodes
      unless names.mergeSort == ps.eraseDups.mergeSort && z.cost ≤ 6*n do
        throw (IO.userError s!"palindromic tree {w}")
      for (p,entry) in z.value.nodes do
        let earlier := (List.range (n+1)).find? fun k => decide (p <:+ (w.take k))
        let link := (p.tails.drop 1).find? fun v => v == v.reverse
        unless earlier == some entry.firstEnd && link == some entry.link do
          throw (IO.userError s!"palindromic link {w} {p}")

def lyndon : IO Unit := do
  for n in List.range 9 do
    for w in (List.replicate n [0,1,2]).sections do
      let z := Duval.factor w
      let ordered := z.value == z.value.mergeSort.reverse
      let valid := z.value.all fun p =>
        p != [] && (p.tails.drop 1).all fun q => q == [] || decide (p < q)
      unless ordered && valid && z.value.flatten == w && z.cost ≤ 2*n-2 do
        throw (IO.userError s!"Lyndon factorization {w}")
      let rot := Duval.rotation w
      let best := (List.range n).foldl (fun a i => min a (w.drop i ++ w.take i)) w
      unless rot.value == best && rot.cost ≤ 4*n-2 do
        throw (IO.userError s!"least rotation {w}")

def main : IO Unit := do
  lyndon
  trees
  automata
  rotations
  suffixes
  edits
  required
  ranks
  palindromes
