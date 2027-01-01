module
public import AlgorithmAnalysis.DataStructures.Fenwick
public meta import AlgorithmAnalysis.DataStructures.Fenwick

@[expose] public section
open AlgorithmAnalysis

def main : IO Unit := do
  for n in [:24] do
    let a := (List.range n).toArray.map fun i => Int.ofNat ((11*i + n) % 17) - 8
    let pref := RangeSums.build a
    let idx := Fenwick.build a
    unless pref.cost == n && Fenwick.cells idx.value == n &&
        idx.cost == n - RankCarry.pop n do throw (IO.userError s!"build {n}")
    let mut d := RangeSums.empty n
    let mut t := (Fenwick.start n).value
    let mut expected := Array.replicate n (0 : ℤ)
    for l in [:n + 1] do
      let changed := Fenwick.add idx.value l (-4)
      unless changed.cost ≤ Fenwick.bits n && (l != 0 || changed.cost == Fenwick.bits n) do
        throw (IO.userError s!"update charge {n} {l}")
      for r in [l:n + 1] do
        let reference := (a.extract l r).toList.sum
        let q := Fenwick.query idx.value l r
        let p := RangeSums.query pref.value l r
        unless q.value == reference && p.value == reference && p.cost == 2 &&
            q.cost == RankCarry.pop l + RankCarry.pop r &&
            (Fenwick.query changed.value l r).value == reference - (if l < r then 4 else 0) do
          throw (IO.userError s!"query {n} {l} {r}")
        let δ := Int.ofNat ((n + r * l) % 7) - 3
        let direct := RangeSums.rangeAdd d l r δ
        let dynamic := Fenwick.rangeAdd t l r δ
        unless direct.cost == 2 && dynamic.cost ≤ 2 * Fenwick.bits (n + 1) do
          throw (IO.userError s!"endpoints {n} {l} {r}")
        d := direct.value
        t := dynamic.value
        for k in [l:r] do expected := expected.modify k (· + δ)
        let full := RangeSums.recover d
        unless full.cost == n && full.value == #[0] ++ expected do
          throw (IO.userError s!"batch {n} {l} {r}")
        for k in [:n] do
          let got := Fenwick.point t k
          unless got.value == expected[k]! && got.cost == RankCarry.pop (k + 1) do
            throw (IO.userError s!"point {n} {l} {r} {k}")
