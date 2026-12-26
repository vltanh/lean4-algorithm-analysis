module
public import AlgorithmAnalysis.Graphs.Paths.AllPairs
public meta import AlgorithmAnalysis.Graphs.Paths.AllPairs

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.AllPairs

def checkGraph {n : ℕ} (g : Closure.Input n) (tag : String) : IO Unit := do
  let xs := List.finRange n
  let m := (xs.map fun i => (xs.filter fun j => (g i j).isSome).length).sum
  let ref := Closure.read (Closure.table g)
  let fails := xs.any fun i => ref i i == .neg
  let z := johnson g
  let srch := if fails then 0 else n * (n * (n - 1) / 2 + m)
  let rate : Phase → ℕ := fun | .scan => 2 | .check => 3 | .search => 5
  let bill := z.charge Unit (Profile.price rate)
  let init := prepare g
  let test := check g init.value
  unless init.cost == (n - 1) * m && test.cost == m && test.value == !fails &&
      z.cost .scan == init.cost && z.cost .check == m && z.cost .search == srch &&
      bill.cost == 2 * ((n - 1) * m) + 3 * m + 5 * srch do
    throw (IO.userError s!"phase count or feasibility {tag}")
  match z.value with
  | none => unless fails do throw (IO.userError s!"rejected {tag}")
  | some r =>
    unless !fails && xs.all (fun s => xs.all (fun t => r s t == ref s t)) do
      throw (IO.userError s!"distances {tag}")

def main : IO Unit := do
  for n in [:3] do
    for code in [:5^(n*n)] do
      checkGraph (n := n) (fun i j =>
        let a := code / 5^(i.val*n + j.val) % 5
        if a == 0 then none else some ((a : ℤ) - 2)) s!"n={n} code={code}"
  for mask in [:512] do
    let q : Closure.Input 3 := fun i j =>
      if mask.testBit (3*i.val + j.val) then some ((mask + i.val + j.val) % 3 : ℕ)
      else none
    checkGraph (n := 3) (fun i j => (q i j).map (· - 1)) s!"signed {mask}"
    checkGraph (n := 3) (fun i j => (q i j).map (· + (i.val : ℤ) - j.val)) s!"feasible {mask}"
  checkGraph (n := 5) (fun i j =>
    match i.val, j.val with
    | 0, 1 => some (-2)
    | 1, 0 => some 2
    | 2, 3 => some (-3)
    | 3, 2 => some 2
    | _, _ => none) "negative cycle in a disconnected component"
  IO.println "Johnson and signed closure checks passed"
