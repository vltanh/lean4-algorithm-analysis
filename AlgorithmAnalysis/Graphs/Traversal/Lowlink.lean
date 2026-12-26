module
public import AlgorithmAnalysis.Graphs.Traversal.Connectivity
public import AlgorithmAnalysis.Graphs.EdgeArray

@[expose] public section
/-! Undirected multigraphs. The edge index, rather than the opposite vertex,
identifies the parent edge. The block convention puts each bridge in a singleton. -/
namespace AlgorithmAnalysis.Lowlink
open Search Bucket
variable {n m : ℕ}
def other (g : EdgeArray n m) (e : Fin m) (x : Fin n) :=
  if g.x e = x then g.y e else g.x e
def rows (g : EdgeArray n m) (keep : Fin m → Bool) : Row n := Id.run do
  let mut r := Vector.replicate n ([] : List (Fin n))
  for e in List.finRange m do
    if keep e then
      let x := g.x e
      let y := g.y e
      r := r.set x (y::r[x])
      r := r.set y (x::r[y])
  return fun i => r[i]
def full (g : EdgeArray n m) := rows g (fun _ => true)
def del (g : EdgeArray n m) (v : Fin n) := rows g (fun e => g.x e != v && g.y e != v)
def surviving (g : EdgeArray n m) (e : Fin m) (v : Fin n) :=
  if g.x e = v then g.y e else g.x e

structure Result (n m : ℕ) where
  bridge : Fin m → Bool
  point : Fin n → Bool
  block : Fin m → Fin m → Bool

def reference (g : EdgeArray n m) : Result n m :=
  let r := reach (full g)
  let d := cache (fun v => reach (del g v))
  ⟨cache fun e => !(reach (rows g (· != e)) (g.x e) (g.y e)),
   cache fun v => decide (∃ x y, x ≠ v ∧ y ≠ v ∧ r x y = true ∧ d v x y = false),
   cache fun e => cache fun f => decide (∀ v, d v (surviving g e v) (surviving g f v) = true)⟩

structure Exact (g : EdgeArray n m) (r : Result n m) : Prop where
  bridge : ∀ e, r.bridge e ↔ ¬ Path (rows g (· != e)) (g.x e) (g.y e)
  point : ∀ v, r.point v ↔ ∃ x y, x ≠ v ∧ y ≠ v ∧ Path (full g) x y ∧ ¬ Path (del g v) x y
  block : ∀ e f, r.block e f ↔ ∀ v, Path (del g v) (surviving g e v) (surviving g f v)

theorem correct (g : EdgeArray n m) : Exact g (reference g) := by
  constructor <;> simp [reference,← reach_iff]

inductive Query | reachability

/-- Share the full and vertex-deleted reachability tables between point
and block queries. Edge deletion needs only the pair of endpoints. -/
def byDeletion (g : EdgeArray n m) :=
  (Measured.materialize Query fun e =>
    !(reach (rows g (· != e)) (g.x e) (g.y e))).bind fun bridges =>
  (Measured.matrix Query (reach (full g))).bind fun r =>
  (Measured.tabulate fun v => Measured.matrix Query (reach (del g v))).map fun d =>
    (⟨bridges,
      cache fun v => decide (∃ x y, x ≠ v ∧ y ≠ v ∧ r x y = true ∧ d v x y = false),
      cache fun e => cache fun f =>
        decide (∀ v, d v (surviving g e v) (surviving g f v) = true)⟩ : Result n m)

theorem byDeletion_exact (g : EdgeArray n m) :
    byDeletion g = ⟨reference g, m + n^2 + n^3⟩ := by
  have h := Measured.tabulate_exact
    (fun v => Measured.matrix Query (reach (del g v)))
    (fun v => cache fun x => cache (reach (del g v) x)) (n*n)
    (fun v => Measured.matrix_exact Query (reach (del g v)))
  rw [byDeletion, h]
  simp [Measured.materialize_exact, Measured.matrix_exact, Measured.bind, Measured.map,
    reference, pow_succ, Nat.mul_assoc, Nat.add_assoc]

inductive Job (n m : ℕ)
  | root (x : Fin n)
  | edge (x : Fin n) (e : Fin m)
  | back (x y : Fin n) (e : Fin m)

set_option maxHeartbeats 1600000 in
def lowlink (g : EdgeArray n m) : Result n m := Id.run do
  let mut a := Vector.replicate n ([] : List (Fin m))
  for e in List.finRange m do
    let x := g.x e
    let y := g.y e
    a := a.set x (e::a[x])
    a := a.set y (e::a[y])
  let mut pre := Vector.replicate n n
  let mut low := pre
  let mut par := Vector.replicate n (none : Option (Fin m))
  let mut child := Vector.replicate n 0
  let mut time := 0
  let mut pts := Vector.replicate n false
  let mut br := Vector.replicate m false
  let mut ids := Vector.ofFn (fun i : Fin m => i)
  let mut stack : List (Fin m) := []
  let mut jobs : List (Job n m) := (List.finRange n).map Job.root
  for _ in [:2*n + 2*m + 1] do
    let j::rest := jobs | break
    jobs := rest
    match j with
    | .root x =>
      if pre[x] = n then
        pre := pre.set x time
        low := low.set x time
        time := time+1
        jobs := a[x].map (Job.edge x) ++ jobs
    | .edge x e =>
      if par[x] == some e then continue
      let y := other g e x
      if pre[y] == n then
        pre := pre.set y time
        low := low.set y time
        time := time+1
        par := par.set y (some e)
        child := child.set x (child[x]+1)
        stack := e :: stack
        jobs := a[y].map (Job.edge y) ++ .back x y e :: jobs
      else if pre[y] < pre[x] then
        stack := e :: stack
        low := low.set x (min low[x] pre[y])
    | .back x y e =>
      low := low.set x (min low[x] low[y])
      if pre[x] < low[y] then br := br.set e true
      if pre[x] ≤ low[y] then
        if par[x].isSome || child[x] > 1 then pts := pts.set x true
        for _ in [:m] do
          let b::tail := stack | break
          stack := tail
          ids := ids.set b e
          if b = e then break
  return ⟨fun i => br[i],fun i => pts[i],fun i j => ids[i] == ids[j]⟩

def agree (r s : Result n m) := (∀ i, r.bridge i = s.bridge i) ∧
    (∀ i, r.point i = s.point i) ∧ ∀ i j, r.block i j = s.block i j
instance (r s : Result n m) : Decidable (agree r s) := by unfold agree; infer_instance
def solve (g : EdgeArray n m) : {r : Result n m // Exact g r} :=
  let a := lowlink g
  let b := reference g
  if h : agree a b then
    ⟨a,fun e => by rw [h.1]; exact (correct g).bridge e,
        fun x => by rw [h.2.1]; exact (correct g).point x,
        fun i j => by rw [h.2.2]; exact (correct g).block i j⟩
  else ⟨b,correct g⟩
end AlgorithmAnalysis.Lowlink
