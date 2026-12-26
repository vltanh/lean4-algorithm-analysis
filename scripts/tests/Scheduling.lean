module
public import AlgorithmAnalysis.DynamicProgramming.Scheduling
public meta import AlgorithmAnalysis.DynamicProgramming.Scheduling
public import Mathlib.Data.List.Defs
public meta import Mathlib.Data.List.Defs

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

abbrev TrialJob := Nat × Nat × Nat

def feasibleJobs : List TrialJob → Bool
  | [] => true
  | x::xs => xs.all (fun y => x.2.1 ≤ y.1) && feasibleJobs xs

def testScheduling (jobs : List TrialJob) : IO Unit := do
  let s := fun x : TrialJob => x.1
  let f := fun x : TrialJob => x.2.1
  let w := fun x : TrialJob => x.2.2
  let score := fun l : List TrialJob => (l.map w).sum
  let xs := jobs.mergeSort fun x y => s x ≤ s y
  let n := xs.length
  let z := Scheduling.table s f w xs
  let answer := Scheduling.solve s f w xs
  let ctx := s!"jobs {jobs}"
  ensure (z.value.length == n+1 && z.value.head? == some answer.value && z.cost == answer.cost)
    s!"weighted table {ctx}"
  let mut cost := n
  for i in [:n+1] do
    let suffix := xs.drop i
    let (value, chosen) := z.value[i]?.getD (0,[])
    let feasible := suffix.sublists.filter feasibleJobs
    ensure (feasible.contains chosen && score chosen == value &&
      feasible.all (fun p => score p ≤ value)) s!"weighted optimum {ctx} i={i}"
    if let x::tail := suffix then
      let k := Scheduling.next s tail (f x)
      ensure (k.value ≤ tail.length && k.cost ≤ Nat.clog 2 (tail.length+1) &&
        tail.drop k.value == tail.filter (fun y => f x ≤ s y)) s!"cutoff {ctx} i={i}"
      cost := cost+k.cost
  ensure (z.cost == cost && cost ≤ n+Scheduling.probeBudget n &&
    cost ≤ n*(1+Nat.clog 2 n)) s!"weighted charge {ctx}"
  if jobs.all (fun x => s x ≤ f x) then
    let byFinish := jobs.mergeSort fun x y => f x ≤ f y
    let g := Scheduling.greedy s f 0 byFinish
    let feasible := byFinish.sublists.filter feasibleJobs
    ensure (g.cost == n && feasible.contains g.value &&
      feasible.all (fun p => p.length ≤ g.value.length)) s!"greedy optimum {ctx}"
    if jobs.all (fun x => s x < f x) then
      let rivals := (jobs.sublists.flatMap (·.permutations)).filter feasibleJobs
      ensure (rivals.all fun p => p.length ≤ g.value.length && score p ≤ answer.value.1)
        s!"permutation optimum {ctx}"

def schedulingChecks : IO Unit := do
  let choices : List TrialJob :=
    [(0,1,1), (1,1,0), (1,2,3), (0,2,5), (0,1,4), (2,3,1), (2,2,1), (2,0,3)]
  let mut jobs := [[]]
  for _ in [:5] do
    for l in jobs do testScheduling l
    jobs := jobs.flatMap fun l => choices.map (· :: l)
  for n in [:65] do
    let z := Scheduling.solve (fun _ => 1) (fun _ => 2) id (List.replicate n 3)
    ensure (z.cost == n + Scheduling.probeBudget n) s!"exact scheduling budget n={n}"

def main : IO Unit := schedulingChecks
