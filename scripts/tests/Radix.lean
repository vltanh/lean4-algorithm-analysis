module
public import AlgorithmAnalysis.Sequences.Radix
public meta import AlgorithmAnalysis.Sequences.Radix

@[expose] public section
open AlgorithmAnalysis.Radix

def partialSort (b i : Nat) (xs : List Nat) :=
  let y := sort (b+1) (Nat.succ_pos _) Prod.fst xs.zipIdx i
  (y.value,y.cost)

def verify (xs : List Nat) (b i : Nat) :=
  let y := partialSort b i xs
  let k := (b+1)^i
  let expected := xs.zipIdx.mergeSort (fun x y => decide (x.1%k ≤ y.1%k))
  y.1 == expected && y.2 == i*(xs.length+b+1) &&
    xs.all fun key =>
      let keep := fun x : Nat × Nat => x.1%k == key%k
      y.1.filter keep == xs.zipIdx.filter keep

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [] :: ((words n).flatMap fun xs => [0,1,2,5,8,16].map fun x => x :: xs)

def main : IO Unit := do
  for xs in [[6,3,16,6,25], [25,6,3,16,6,7], []] ++ words 4 do
    for b in [0,1,2,3,4,5,9] do
      for i in [:6] do
        unless verify xs b i do
          throw (IO.userError s!"Unstable distribution or cost for {xs}, base {b+1}, passes {i}")
  let y := distribute (fun i : Fin 0 => i) []
  unless y.value == [] && y.cost == 0 do
    throw (IO.userError "Empty distribution")
  IO.println "Stable digit distribution and exact work passed"
