module
public import AlgorithmAnalysis.Profile.Systems.Queries
public meta import AlgorithmAnalysis.Profile.Systems.Queries

/-! Differential tests against explicit bounded runs and enumerated cycles. -/

@[expose] public section
open AlgorithmAnalysis.Profile AlgorithmAnalysis.Profile.Network

namespace ProfileChecks
abbrev V := Fin 2
abbrev Cost := V → ℕ
abbrev Net := Network 2 V

def check (p : Bool) (what : String) : IO Unit := do
  unless p do throw (IO.userError what)

def cost (x y : ℕ) : Cost := fun i => if i = 0 then x else y

/-- Enumerate paths without pruning. -/
def brute (N : Net) : ℕ → V → List Cost
  | 0, _ => []
  | k+1, s =>
    (if N.exit s then [0] else []) ++
      (N.row s).flatMap fun (a,t) => (brute N k t).map (a + ·)

def maximal (l : List Cost) :=
  (l.filter fun x => l.all fun y => !decide (x ≤ y) || decide (x = y)).toFinset

def edge (N : Net) (s t : V) := (N.row s).any fun e => e.2 == t

def reaches (N : Net) (s t : V) := s == t || edge N s t

def unbounded (N : Net) (s i : V) :=
  (List.finRange 2).any fun x => reaches N s x &&
    ((List.finRange 2).any fun y => N.exit y && reaches N x y) &&
    (N.row x).any fun e => e.1 i > 0 && reaches N e.2 x

def oracle (N : Net) (s i : V) :=
  if unbounded N s i then Peak.unbounded else
    match ((brute N 2 s).map (· i)).max? with
    | none => Peak.unreachable
    | some v => Peak.finite v

def events (N : Net) (k : ℕ) :=
  ((List.range k).map fun j => ((List.finRange 2).map fun s =>
    (if N.exit s then 1 else 0) + ((N.row s).map fun e =>
      (maximal (brute N j e.2)).card).sum).sum).sum

def sample (tag : String) (N : Net) : IO Unit := do
  let counts := N.classify
  let all := N.solve
  let vs := List.finRange 2
  check (counts.cost .candidate == events N 3 &&
    counts.cost .propagation == N.arcs && all.cost == counts.cost .candidate) s!"work {tag}"
  let F := fun s => maximal (brute N 2 s)
  check (all.value.isNone == vs.any (fun s => vs.any (unbounded N s))) s!"finite {tag}"
  for i in vs do
    let p := N.peak i
    for s in vs do
      check (p.value s == oracle N s i) s!"counter {tag} {s} {i}"
  for s in vs do
    for k in List.range 5 do
      check (decide ((N.run k).value s = maximal (brute N k s))) s!"frontier {tag} {s} {k}"
    if let some t := all.value then
      check (decide (t s = F s)) s!"table {tag} {s}"
    let want := if vs.any (unbounded N s) then none else some (F s)
    check (decide (counts.value s = want)) s!"classify {tag} {s}"

def make (mask accept : ℕ) : Net :=
  ⟨fun s => accept.testBit s.val,fun s => (List.finRange 2).filterMap fun t =>
    match (mask / 4^(2*s.val+t.val)) % 4 with
    | 0 => none
    | 1 => some (0,t)
    | 2 => some (cost 1 0,t)
    | _ => some (cost 0 1,t)⟩

def checks : IO Unit := do
  for mask in List.range 256 do
    for accept in List.range 4 do
      sample s!"network {mask} {accept}" (make mask accept)
  sample "parallel" ⟨(· == 1),fun s => if s = 0 then
    [(cost 1 0,1),(cost 0 1,1),(cost 1 0,1),(0,0)] else []⟩
  sample "masked growth" ⟨fun _ => true,fun s => if s = 0 then
    [(cost 100 0,1),(cost 1 0,0)] else []⟩
  let empty : Network 0 (Fin 0) := ⟨Fin.elim0,Fin.elim0⟩
  check (empty.solve.value.isSome && empty.solve.cost == 0) "empty"
  let silent : Network 1 (Fin 0) := ⟨fun _ => true,fun _ => [(0,0)]⟩
  check (silent.solve.value.isSome && silent.solve.cost == 3) "empty index type"
  let peakCase : Network 4 V := ⟨(· == 3),fun s => match s with
    | 0 => [(0,1),(cost 100 1,3)]
    | 1 => [(cost 1 0,1),(cost 0 1,3)]
    | 2 => [(cost 1 0,2)]
    | 3 => []⟩
  check (decide ((peakCase.run 4).value 0 = (peakCase.run 5).value 0) &&
    (peakCase.peak 0).value 0 == .unbounded && (peakCase.peak 1).value 0 == .finite 1 &&
    (peakCase.peak 0).value 2 == .unreachable &&
    (peakCase.classify.value 2).isSome) "growth visible in a successor only"

end ProfileChecks

def main : IO Unit := do
  ProfileChecks.checks
