module
public import AlgorithmAnalysis.Graphs.Constraints.Horn
public meta import AlgorithmAnalysis.Graphs.Constraints.Horn

@[expose] public section
open AlgorithmAnalysis.Horn

def accepts (mask : ℕ) (c : Clause ℕ) :=
  !(c.body.all mask.testBit) || c.head.any mask.testBit

def check (cs : List (Clause ℕ)) : IO Unit := do
  let answer := solve cs
  let candidates := List.range 8
  let models := candidates.filter fun mask => cs.all (accepts mask)
  match answer.value with
  | none =>
    unless models.isEmpty do throw (IO.userError s!"false conflict {repr cs}")
  | some s =>
    unless !models.isEmpty && (List.range 3).all
        (fun x => decide (x ∈ s) == models.all (fun mask => mask.testBit x)) do
      throw (IO.userError s!"least assignment {repr cs}")
  let definite := cs.filter fun c => c.head.isSome
  let all := candidates.filter fun mask => definite.all (accepts mask)
  let unused := (cs.map fun c =>
    let missing := c.body.countP (fun x => !(all.all fun mask => mask.testBit x))
    if missing == 0 then 0 else missing+1).sum
  unless answer.cost + unused == 2 * size cs do
    throw (IO.userError s!"counter accounting {repr cs}")

def main : IO Unit := do
  let bodies := [[], [0], [1], [2], [0,1], [1,2], [2,0], [0,1,2], [1,1]]
  let clauses := bodies.flatMap fun xs =>
    [none, some 0, some 1, some 2].map fun y => Clause.mk xs y
  check []
  for a in clauses do
    check [a]
    for b in clauses do
      check [a,b]
      for c in clauses do check [a,b,c]
  check [⟨[0,0],some 1⟩,⟨[1,1,1],some 2⟩,⟨[0,2],none⟩,⟨[],some 0⟩]
  check [⟨[0],some 1⟩,⟨[1],some 2⟩,⟨[2],some 0⟩,⟨[1],none⟩]
