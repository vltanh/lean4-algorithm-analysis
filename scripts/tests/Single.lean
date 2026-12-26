module
public import AlgorithmAnalysis.Profile.Tests.Single
public meta import AlgorithmAnalysis.Profile.Tests.Single

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def capVectors {n : ℕ} (b : Fin n → ℕ) : List (Fin n) → List (Fin n → ℕ)
  | [] => [fun _ => 0]
  | i::is => (capVectors b is).flatMap fun x =>
      (List.range (b i + 1)).map fun v => Function.update x i v

open AlgorithmAnalysis.Profile in
def testCaps {n : ℕ} (b : Fin n → ℕ) : IO Unit := do
  let vs := List.finRange n
  let u := capVectors b vs
  let caps := capVectors (fun i => b i + 1) vs
  let chosen := targets b
  let required := u.filter fun x => decide (x ∈ chosen)
  let ctx := s!"caps {vs.map b}"
  let seen := fun t x => u.all fun y =>
    cap t x > cap t y || vs.all fun i => x i ≤ y i
  ensure (u.length == (box b).card && chosen.card == required.length &&
    required.length + (vs.map fun i => b i - 1).sum +
      (if vs.all fun i => b i == 0 then 0 else 1) == u.length) ctx
  for x in u do
    ensure (required.any fun t => seen t x) s!"suffices {ctx}"
    for t in caps do
      let exposed := seen t x
      let formula := vs.all fun i =>
        x i ≤ t i && vs.all fun j =>
          i == j || x i == 0 || x j == b j || t j ≤ x j
      ensure (exposed == formula) s!"point {ctx}"
      if exposed && decide (x ∈ chosen) then
        ensure (vs.all fun i => min (t i) (b i) == x i) s!"required {ctx}"
  if u.length ≤ 9 then
    let families := u.sublists
    for f in families do
      let adequate := u.all fun x => f.any (fun t => seen t x)
      let contains := required.all fun x => f.any fun t => vs.all fun i => t i == x i
      ensure (adequate == contains) s!"adequacy {ctx}"
    let optimum := families.foldl (fun k f =>
      if f.length < k && u.all (fun x => f.any (fun t => seen t x)) then f.length else k)
      (u.length + 1)
    ensure (optimum == chosen.card) s!"optimum {ctx}"

def singleChecks : IO Unit := do
  for n in [:4] do
    for b in capVectors (n := n) (fun _ => if n == 3 then 2 else 3) (List.finRange n) do
      testCaps b

def main : IO Unit := singleChecks
