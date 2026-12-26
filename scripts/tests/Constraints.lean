module
public import AlgorithmAnalysis.Graphs.Applications.Constraints
public meta import AlgorithmAnalysis.Graphs.Applications.Constraints

@[expose] public section
open AlgorithmAnalysis Matching

def assertOK (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def graphCheck (n mask : ℕ) : IO Unit := do
  let vs := List.finRange n
  let g : Graph n := fun i j => mask.testBit (i.val*n+j.val)
  let adjacent := fun i j => i != j && (g i j || g j i)
  let count := fun s => (vs.filter (fun x => Nat.testBit s x.val)).length
  let choices := List.range (2^n)
  let clique := fun (s : ℕ) => vs.all fun i => vs.all fun j =>
    !(i != j && s.testBit i.val && s.testBit j.val) || adjacent i j
  let covered := fun (s : ℕ) => vs.all fun i => vs.all fun j =>
    !adjacent i j || s.testBit i.val || s.testBit j.val
  let c := ((choices.filter clique).map count).foldl max 0
  let v := ((choices.filter covered).map count).foldl min n
  let omega := Clique.number g
  let kappa := Clique.vertexCover g
  let chi := Coloring.chromatic g
  let msg := s!"order {n}, graph {mask}"
  assertOK (omega.value == c && kappa.value == v) s!"extrema {msg}"
  for z in [omega,kappa,chi] do
    assertOK (z.cost .calls ≤ Nat.clog 2 (n+1) &&
      z.cost .work ≤ z.cost .calls * Assign.budget n n) s!"optimization cost {msg}"
  for k in [:n+2] do
    let proper := fun (a : ℕ) => vs.all fun i => vs.all fun j =>
      !adjacent i j || (a / k^i.val % k != a / k^j.val % k)
    let possible := (List.range (k^n)).any proper
    let colors := Coloring.color g k
    let dense := Clique.find g k
    assertOK (colors.value.isSome == possible && decide (chi.value ≤ k) == possible &&
      colors.cost ≤ Assign.budget k n) s!"color {msg} k={k}"
    assertOK (dense.value.isSome == decide (k ≤ c) &&
      dense.cost ≤ Assign.budget n k) s!"clique {msg} k={k}"
    if let some f := colors.value then
      assertOK (vs.all fun i => vs.all fun j => !adjacent i j || f i != f j)
        s!"color witness {msg}"
  let h : Graph n := fun i j => g j i
  let expected := vs.permutations.any fun p =>
    let f (x : Fin n) := p[x.val]?.getD x
    vs.all fun i => vs.all fun j => g i j == h (f i) (f j)
  let iso := Embedding.embed g h true
  assertOK (iso.value.isSome == expected) s!"transpose isomorphism {msg}"

def main : IO Unit := do
  for m in [:5] do
    let f : Assign.Rule ℕ ℕ Unit := ⟨fun _ => List.range m,fun _ _ _ => some (),fun _ => false⟩
    for n in [:7] do
      let z := f.run (List.range n) ()
      assertOK (z.value.isNone && z.cost == Assign.budget m n) s!"full search {n} {m}"
  for n in [:4] do
    for mask in [:2^(n*n)] do graphCheck n mask
  for n in [:9] do
    let z := Queens.solve n
    assertOK (z.value.isSome == (n != 2 && n != 3) &&
      z.cost ≤ Assign.budget n n) s!"queens {n}"
    if let some f := z.value then
      let vs := List.finRange n
      let diff (a b : ℕ) := max a b - min a b
      assertOK (vs.all fun i => vs.all fun j =>
        i == j || (f i != f j && diff i.val j.val != diff (f i).val (f j).val))
        s!"queen witness {n}"
  IO.println "Finite search and optimization checks passed"
