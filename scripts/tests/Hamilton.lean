module
public import AlgorithmAnalysis.Graphs.Applications.Hamilton
public meta import AlgorithmAnalysis.Graphs.Applications.Hamilton
public import Mathlib.Data.List.Defs
public meta import Mathlib.Data.List.Defs

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def permuteChecks : IO Unit := do
  let reject : Permute.Rule ℕ Unit := ⟨fun _ _ => some (), fun _ => false⟩
  for k in [:6] do
    let cap := Permute.budget k
    ensure (k.factorial ≤ cap && cap + 2 ≤ 4*k.factorial) s!"permutation bound {k}"
    for mask in [:2^k] do
      let l := (List.range k).map fun i => mask / 2^i % 2
      let full := reject.solve () l
      ensure (full.value.isNone && full.cost == cap) s!"exhaustive rejection {l}"
      for seed in [:7] do
        let r : Permute.Rule ℕ ℕ := {
          extend := fun x y => if x + y == seed % 4 then none else some ((x*3 + y + 1) % 5)
          accept := fun x => x ≤ seed % 5 }
        let z := r.solve seed l
        let expected := l.permutations.any (r.feasible seed)
        ensure (z.cost ≤ cap && z.value.isSome == expected) s!"permutation search {l} {seed}"
        if let some p := z.value then
          ensure (decide (p.Perm l) && r.feasible seed p) s!"permutation witness {l} {seed}"

def testHamilton (n mask : ℕ) : IO Unit := do
  let vs := List.finRange n
  let edge := fun (x y : Fin n) =>
    if n == 4 then x != y && mask.testBit
      ((n-1)*x.val + (if y.val < x.val then y.val else y.val-1))
    else mask.testBit (n*x.val + y.val)
  let a : Bucket.Row n := fun x => vs.flatMap fun y => if edge x y then [y,y] else []
  let cap := Permute.budget (n-1)
  for s in vs do
    let candidates := (vs.erase s).permutations
    for close in [false, true] do
      let ok := fun (p : List (Fin n)) =>
        let path := if close then p ++ [s] else p
        (path.zip path.tail).all fun (x,y) => edge x y
      let expected := candidates.any fun l => ok (s::l)
      let z := Hamilton.solve a s close
      let ctx := s!"n={n} mask={mask} start={s} close={close}"
      ensure (z.cost ≤ cap && z.value.isSome == expected) s!"Hamilton existence {ctx}"
      if let some p := z.value then
        ensure (p.head? == some s && decide (p.Perm vs) && ok p) s!"Hamilton path {ctx}"

def hamiltonChecks : IO Unit := do
  permuteChecks
  for n in [1:5] do
    for mask in [:2^(if n == 4 then n*(n-1) else n*n)] do testHamilton n mask
  for n in [1:8] do
    let vs := List.finRange n
    for s in vs do
      let z := Hamilton.solve (fun _ => vs.erase s) s true
      ensure (z.value.isNone && z.cost == Permute.budget (n-1)) s!"Hamilton sharp {n} {s}"

def main : IO Unit := hamiltonChecks
