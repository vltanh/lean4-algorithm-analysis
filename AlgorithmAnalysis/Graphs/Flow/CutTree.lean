module
public import AlgorithmAnalysis.Graphs.Flow.Flow
public import AlgorithmAnalysis.Graphs.Traversal.Connectivity

@[expose] public section
/-! Gusfield's parent updates use n-1 flow calls. Lower bounds use the
original terminal pairs from the phases, which can differ from final tree edges. -/
namespace AlgorithmAnalysis.Flow
open Search
variable {n : ℕ}
structure Link (n : ℕ) where
  x : Fin n
  y : Fin n
  f : Mat n

structure Tree (n : ℕ) where
  parent : Fin n → Fin n
  value : Fin n → ℤ
  links : List (Link n)

def gomoryHu (c : Mat n) (root : Fin n) : Tree n := Id.run do
  let mut parent := Vector.replicate n root
  let mut w := Vector.replicate n (0:ℤ)
  let mut links := []
  for x in List.finRange n do
    if x = root then continue
    let y := parent[x]
    let r := dinic c x y
    links := ⟨x,y,r.f⟩ :: links
    let v := div r.f x
    for z in List.finRange n do
      if z != x && parent[z] == y && r.side z then parent := parent.set z x
    if r.side parent[y] then
      parent := parent.set x parent[y]
      parent := parent.set y x
      w := w.set x w[y]
      w := w.set y v
    else w := w.set x v
  return ⟨fun i => parent[i],fun i => w[i],links⟩

structure Bond (c : Mat n) where
  x : Fin n
  y : Fin n
  w : ℤ
  lower : ∀ a, Sep x y a → w ≤ cut c a

/-- Verify the capacity/conservation inequalities once for all thresholds.
The checked representation no longer needs a flow matrix per link. -/
def compress (c : Mat n) (a : Tree n) : List (Bond c) :=
  a.links.flatMap fun e =>
    let back := fun i j => -e.f i j
    let fw : List (Bond c) := if h : Feasible c e.x e.y e.f then
        [⟨e.x,e.y,div e.f e.x,fun _ u => duality h u⟩] else []
    let bw : List (Bond c) := if h : Feasible c e.y e.x back then
        [⟨e.y,e.x,div back e.y,fun _ u => duality h u⟩] else []
    fw ++ bw

def rows {c : Mat n} (links : List (Bond c)) (k : ℤ) : Bucket.Row n :=
  fun x => links.filterMap fun e =>
    if e.x = x ∧ k ≤ e.w then some e.y else none

theorem chain_bound {c : Mat n} {links : List (Bond c)} {k : ℤ}
    {x y : Fin n} (h : Path (rows links k) x y) (a : Side n)
    (u : a x = true) (v : a y = false) : k ≤ cut c a := by
  induction h with
  | root => simp [u] at v
  | @step i j _ e ih =>
    cases b : a i with
    | false => exact ih b
    | true =>
      simp only [rows,List.mem_filterMap] at e
      obtain ⟨l,_,m⟩ := e
      split at m
      next p =>
        cases Option.some.inj m
        exact p.2.trans (l.lower a ⟨by rw [p.1]; exact b,v⟩)
      next => contradiction

def remove (a : Tree n) (i : Fin n) : Bucket.Row n :=
  fun x => (List.finRange n).filter fun y =>
    (x != i && a.parent x == y) || (y != i && a.parent y == x)

/-- Select the lightest fundamental cut separating the requested pair. -/
def query (a : Tree n) (x y : Fin n) : Option (ℤ × Side n) := Id.run do
  let mut best : Option (ℤ × Side n) := none
  for i in List.finRange n do
    if a.parent i = i then continue
    let d := (Bucket.dfs (remove a i) [x]).1
    if d[y].isNone && best.elim true (fun b => decide (a.value i < b.1)) then
      best := some (a.value i,fun j : Fin n => d[j].isSome)
  return best
def MinSide (c : Mat n) (x y : Fin n) (r : ℤ × Side n) :=
  Sep x y r.2 ∧ cut c r.2 = r.1 ∧ ∀ b, Sep x y b → r.1 ≤ cut c b

def certified (c : Mat n) (a : Tree n) (bonds : List (Bond c)) (x y : Fin n) :
    Option {r // MinSide c x y r} := do
  let r ← query a x y
  if h : Sep x y r.2 ∧ cut c r.2 = r.1 ∧ reach (rows bonds r.1) x y = true then
    return ⟨r,h.1,h.2.1,fun b w => chain_bound ((reach_iff _ _ _).mp h.2.2) b w.1 w.2⟩
  else none
end AlgorithmAnalysis.Flow
