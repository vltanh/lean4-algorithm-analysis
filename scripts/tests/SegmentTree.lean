module
public import AlgorithmAnalysis.DataStructures.SegmentTree
public meta import AlgorithmAnalysis.DataStructures.SegmentTree

@[expose] public section
open AlgorithmAnalysis.SegmentTree

structure Word where
  letters : List Nat
  deriving Repr, BEq

instance : Monoid Word where
  one := ⟨[]⟩
  mul u v := ⟨u.letters ++ v.letters⟩
  one_mul x := rfl
  mul_one x := congrArg Word.mk (List.append_nil x.letters)
  mul_assoc a b c := congrArg Word.mk (List.append_assoc a.letters b.letters c.letters)

def atom (n : Nat) : Word := ⟨[n]⟩

def checkTree (h : Nat) (t : Tree Word) (xs : List Word) : IO Unit := do
  let n := 2^h
  unless values t == xs && (read t).letters == xs.flatMap Word.letters do
    throw <| IO.userError s!"cached product {h} {reprStr xs}"
  let mut worst := 0
  for i in List.range (n+3) do
    for j in List.range (n+3) do
      let q := query h t i j
      let want := ((xs.take j).drop i).flatMap Word.letters
      unless q.value.letters == want && q.cost ≤ 2*h-1 do
        throw <| IO.userError s!"query {(h,i,j)} {reprStr xs} returned {reprStr q.value} at cost {q.cost}"
      if i == 0 || n ≤ j then
        unless q.cost ≤ h do throw <| IO.userError s!"prefix or suffix {(h,i,j)}"
      if j ≤ i || n ≤ i || (i == 0 && n ≤ j) then
        unless q.cost == 0 do throw <| IO.userError s!"empty or full {(h,i,j)}"
      worst := max q.cost worst
  unless worst == 2*h-1 && (query h t 0 (n-1)).cost == h &&
      (query h t 1 (n+10)).cost == h &&
      (h < 2 || (query h t 1 (n-1)).cost == 2*h-1) do
    throw <| IO.userError s!"worst case at {h}"

def checks : IO Unit := do
  for h in List.range 6 do
    let n := 2^h
    for base in [0,13] do
      let t := build atom h base
      let xs := (List.range' base n).map atom
      unless t.cost == n-1 do throw <| IO.userError s!"build {h}"
      checkTree h t.value xs
      for k in List.range (n+3) do
        let alt : Word := ⟨[401,500]⟩
        let z := set alt h t.value k
        unless z.cost == (if k < n then h else 0) do
          throw <| IO.userError s!"update {(h,k)}"
        checkTree h z.value (xs.set k alt)
  IO.println "Ordered segment tree tests passed"

def main : IO Unit := do
  checks
