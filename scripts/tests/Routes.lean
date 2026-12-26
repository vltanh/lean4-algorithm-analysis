module
public import AlgorithmAnalysis.Graphs.Traversal.Routes
public meta import AlgorithmAnalysis.Graphs.Traversal.Routes
public import Mathlib.Data.List.Defs
public meta import Mathlib.Data.List.Defs

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def testRoutes (n mask : ℕ) : IO Unit := do
  let vs := List.finRange n
  let edge := fun (x y : Fin n) =>
    if n == 4 then x != y && mask.testBit
      ((n-1)*x.val + (if y.val < x.val then y.val else y.val-1))
    else mask.testBit (n*x.val + y.val)
  let a : Bucket.Row n := fun x => vs.flatMap fun y => if edge x y then [y,y] else []
  let paths := (vs.sublists.flatMap (·.permutations)).filter fun l =>
    (l.zip l.tail).all fun (x,y) => edge x y
  let m := (vs.map fun x => (a x).length).sum
  let b := Postorder.transpose a
  let queueCap := 1 + 2 * (vs.map fun x => (b x).length).sum
  for t in vs do
    let d := Search.distance b t
    for s in vs do
      let ctx := s!"n={n} mask={mask} start={s} target={t}"
      let all := paths.filter fun l => l.head? == some s && l.getLast? == some t
      let len := all.foldl (fun bound l => min bound l.length) (n+1)
      let best := all.filter fun l => l.length == len
      let through := Routes.through a s t
      let q := Routes.measuredThrough a s t
      ensure (q.value == through && q.cost ≤ 1 + 2*m + queueCap)
        s!"membership charge {ctx}"
      ensure (vs.all fun x => through.contains x == best.any (·.contains x))
        s!"shortest route vertices {ctx}"
      let z := Routes.shortest a s t
      let recon := Routes.fromLabels a s d
      ensure (z.value == recon.value && z.cost .inspect == recon.cost &&
        z.cost .inspect ≤ m && z.cost .queue ≤ queueCap && z.value.isSome != best.isEmpty)
        s!"route answer and charge {ctx}"
      if let some l := z.value then
        let inspected := ((l.zip l.tail).map fun (x,y) => (a x).idxOf y + 1).sum
        ensure (best.contains l && best.all (fun q => decide (l ≤ q)) &&
          Routes.inspections a l == inspected && z.cost .inspect == inspected) s!"lexicographic route {ctx}"
        let f := Search.distance a s
        ensure (l.zipIdx.all fun (x,i) => f x == (i : ℕ) && d x == (len-1-i : ℕ))
          s!"meeting labels {ctx}"
      else
        ensure (z.cost .inspect == 0 && d s == ⊤) s!"unreachable {ctx}"
      if n < 4 then
        let rev := Routes.shortest (fun x => (a x).reverse) s t
        ensure (rev.value.isSome != best.isEmpty && rev.cost .inspect ≤ m)
          s!"reverse row order {ctx}"
        if let some l := rev.value then
          ensure (best.contains l && best.all (fun q => decide (q ≤ l)))
            s!"reverse lexicographic route {ctx}"

def routesChecks : IO Unit := do
  for n in [1:5] do
    for mask in [:2^(if n == 4 then n*(n-1) else n*n)] do testRoutes n mask

def main : IO Unit := routesChecks
