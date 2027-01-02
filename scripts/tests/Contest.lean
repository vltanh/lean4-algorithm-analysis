import AlgorithmAnalysis.Advanced.PrefixOrder
import AlgorithmAnalysis.Arithmetic.Bezout
import AlgorithmAnalysis.DataStructures.Distinct
import AlgorithmAnalysis.DataStructures.LiChao
import AlgorithmAnalysis.DynamicProgramming.Bounded
import AlgorithmAnalysis.DynamicProgramming.Candies
import AlgorithmAnalysis.DynamicProgramming.Grundy
import AlgorithmAnalysis.Sequences.Manacher

/-! Cross-check the executable interfaces on small inputs independently
of the theorem statements. Run with lake env lean --run scripts/tests/Contest.lean. -/
open AlgorithmAnalysis

def strings (q : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range q).flatMap fun x => (strings q n).map (x::·)

def possible : List ℕ → List ℕ
  | [] => [0]
  | b::bs =>
    let tail := possible bs
    (List.range (b+1)).flatMap fun i => tail.map (i+·)

def tables : IO Unit := do
  for n in List.range 6 do
    for xs in strings 3 n do
      let t := (Distinct.index n xs).value
      unless t.marks + xs.eraseDups.length == 2*n do
        throw (IO.userError s!"marker count {xs}")
      for r in List.range (n+1) do
        for l in List.range (r+1) do
          let want : ℤ := ((xs.take r).drop l).eraseDups.length
          unless (Distinct.fast t l r).value == want &&
              (Distinct.query t n l r).value == want do
            throw (IO.userError s!"version {xs} {l} {r}")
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

def ranks : IO Unit := do
  let words := (strings 2 3).toArray
  let a := ((List.range 7).map fun i => Kasai.lcp words[i]! words[i+1]!).toArray
  let t := (SparseTable.build min a).value
  for i in List.range 8 do
    for j in List.range 8 do
      for m in List.range 4 do
        for n in List.range 4 do
          let z := PrefixOrder.compareLE t i j m n
          unless z.value == decide (words[i]!.take m ≤ words[j]!.take n) && z.cost ≤ 1 do
            throw (IO.userError s!"prefix ranks {i} {j} {m} {n}")

def envelopes : IO Unit := do
  let choices : List LiChao.Line := [⟨1,0⟩,⟨-1,0⟩,⟨1,-2⟩,⟨0,1⟩,⟨3,3⟩]
  for xs in strings 5 4 do
    let lines := xs.map fun i => (choices[i]?).getD ⟨0,0⟩
    let t := LiChao.build (-4) 3 lines
    for i in List.range 8 do
      let x := (i : ℤ)-4
      let want := lines.foldl (fun z f => min z (LiChao.eval f x)) 40
      unless (LiChao.query (-4) x 40 3 t.value).value == want do
        throw (IO.userError s!"envelope {xs} {x}")

def arithmetic : IO Unit := do
  for a in List.range 8 do
    for b in List.range 8 do
      for i in List.range 6 do
        for j in List.range 6 do
          let r := (i : ℤ)-3
          let s := (j : ℤ)-3
          let p := a.lcm b
          let candidates := if p == 0 then [r,s] else (List.range p).map Int.ofNat
          let want := candidates.find? (fun x => x%a == r%a && x%b == s%b)
          unless (Bezout.canonical a b p r s).value == want do
            throw (IO.userError s!"congruences {a} {b} {r} {s}")
  for i in List.range 8 do
    for j in List.range 6 do
      for c in List.range 11 do
        let mut best := 0
        for u in List.range (i+1) do
          for v in List.range (j+1) do
            if 3*u+2*v ≤ c then best := max best (5*u+4*v)
        unless (Bounded.solve [⟨3,5,i⟩,⟨2,4,j⟩] c).value == best do
          throw (IO.userError s!"bounded packing {i} {j} {c}")

def palindromes : IO Unit := do
  for n in List.range 9 do
    for xs in strings 2 n do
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

def main : IO Unit := do
  palindromes
  tables
  ranks
  envelopes
  arithmetic
  IO.println "Contest tables, ranks, palindromes, envelopes, games, packing and CRT passed"
