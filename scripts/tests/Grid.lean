module
public import AlgorithmAnalysis.DynamicProgramming.Grid
public meta import AlgorithmAnalysis.DynamicProgramming.Grid

@[expose] public section
open AlgorithmAnalysis.Grid

def wordsExact : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (wordsExact n).flatMap fun xs => [true::xs, false::xs]

def words (n : Nat) := (List.range (n+1)).flatMap wordsExact

def subsequences : List Bool → List (List Bool)
  | [] => [[]]
  | x::xs => let u := subsequences xs; u ++ u.map (x::·)

def alignmentCosts : List Bool → List Bool → List Nat
  | [], ys => [ys.length]
  | xs, [] => [xs.length]
  | x::xs, y::ys =>
    let d := alignmentCosts xs ys
    let delete := alignmentCosts xs (y::ys)
    let insert := alignmentCosts (x::xs) ys
    ((d ++ delete ++ insert).map (·+1)) ++ (if x = y then d else [])
termination_by xs ys => xs.length+ys.length
decreasing_by all_goals simp only [List.length_cons]; omega

def tests : IO Unit := do
  let samples := words 4
  let candidates := (words 8).map fun v => (v.length, subsequences v)
  for xs in samples do
    for ys in samples do
      let l := lcs xs ys
      let s := scs xs ys
      let d := edit xs ys
      let n := xs.length * ys.length
      unless l.cost == n && s.cost == n && d.cost == n do
        throw <| IO.userError s!"cost {xs} {ys}"
      let common := (subsequences xs).filter fun v => (subsequences ys).contains v
      unless common.contains l.value && common.all (fun r => r.length ≤ l.value.length) do
        throw <| IO.userError s!"LCS {xs} {ys}"
      let super := subsequences s.value
      unless super.contains xs && super.contains ys &&
        !candidates.any (fun (k,u) => k < s.value.length && u.contains xs && u.contains ys) do
        throw <| IO.userError s!"SCS {xs} {ys}"
      let costs := alignmentCosts xs ys
      unless costs.contains d.value && costs.all (fun k => d.value ≤ k) do
        throw <| IO.userError s!"edit {xs} {ys}"
  IO.println "Exhaustive checks passed"

def main : IO Unit := do
  tests
