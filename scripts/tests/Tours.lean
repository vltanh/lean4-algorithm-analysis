module
public import AlgorithmAnalysis.Graphs.Applications.Tours
public meta import AlgorithmAnalysis.Graphs.Applications.Tours
public import Mathlib.Data.List.Defs
public meta import Mathlib.Data.List.Defs

@[expose] public section

open AlgorithmAnalysis

def ensure (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def testTours (n m mask : ℕ) : IO Unit := do
  let vs := List.finRange (n+1)
  let es := List.finRange m
  let endpoint := fun j : ℕ => (⟨mask / (n+1)^j % (n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1))
  let g : Forest.Graph (n+1) m :=
    ⟨fun e => endpoint (2*e.val), fun e => endpoint (2*e.val+1), fun _ => 0⟩
  let ps := es.permutations
  for s in vs do
    let ctx := s!"n={n+1} m={m} mask={mask} s={s}"
    let expected := ps.any (Search.chain g s)
    let z := Tours.solve g s
    let u := Tours.run g s
    let (used, rest) := u.value
    ensure (decide ((used ++ rest).Perm es) && u.cost == 2 * used.length + 1 &&
      z.cost == u.cost && z.cost ≤ 2*m+1) s!"tour work {ctx}"
    ensure (expected == z.value.isSome && expected == (Search.trail g s).isSome)
      s!"Euler existence {ctx}"
    if let some l := z.value then
      ensure (decide (Search.Euler g s l) && z.cost == 2*m+1) s!"Euler answer {ctx}"
    let r := Search.reach (Tours.arcs g) s
    let covered := es.all fun e => r (g.x e)
    let balanced := vs.any fun t => vs.all fun x =>
      (es.map g.x).count x + (if x == t then 1 else 0) ==
      (es.map g.y).count x + (if x == s then 1 else 0)
    ensure (expected == (balanced && covered)) s!"Euler criterion {ctx}"
    if balanced then
      ensure (Search.chain g s used && es.all fun e =>
        (used.contains e == r (g.x e)) && (rest.contains e != r (g.x e)))
        s!"Euler partition {ctx}"

def toursChecks : IO Unit := do
  for n in [:3] do
    for m in [:(if n == 2 then 4 else 6)] do
      for mask in [:(n+1)^(2*m)] do testTours n m mask

def main : IO Unit := toursChecks
