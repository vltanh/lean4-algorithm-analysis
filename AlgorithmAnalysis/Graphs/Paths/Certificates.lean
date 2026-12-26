module
public import AlgorithmAnalysis.Graphs.Paths.Closure
public import AlgorithmAnalysis.Graphs.Traversal.Connectivity
public import Std.Data.TreeSet

@[expose] public section
/-! A sparse Boolean check for candidate shortest-path rows. A finite entry
must have a tight path from the source. All outgoing inequalities must hold.
For reachable negative cycles the total solver uses signed closure. -/
namespace AlgorithmAnalysis.Closure
open Cost Search
variable {n : ℕ}
abbrev Labels (n : ℕ) := Fin n → Cost
def arcs (g : Input n) (x : Fin n) : List (Fin n) := (List.finRange n).filter (fun y => (g x y).isSome)
def tight (g : Input n) (r : Labels n) (x : Fin n) : List (Fin n) :=
  (arcs g x).filter fun y => match r x, r y, g x y with
    | val a, val b, some w => a+w == b
    | _, _, _ => false
def leB : Cost → ℤ → Bool
  | inf, _ => false
  | neg, _ => true
  | val a, z => a ≤ z
theorem leB_iff (a : Cost) (w) : leB a w ↔ le a w := by cases a <;> simp [leB,le]

def passes (g : Input n) (r : Labels n) (s : Fin n) : Bool :=
  let reachables := (Bucket.dfs (tight g r) [s]).1
  r s == val 0 && (List.finRange n).all fun x => match r x with
    | inf => true
    | neg => false
    | val d => reachables[x].isSome &&
      (arcs g x).all fun y => leB (r y) (d + (g x y).getD 0)

def Exact (g : Input n) (r : Labels n) (s : Fin n) :=
    ∀ y z, le (r y) z ↔ ∃ w ≤ z, Walk g s y w

theorem sound {g : Input n} {r : Labels n} {s : Fin n} (h : passes g r s) : Exact g r s := by
  unfold passes at h
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have init := h.1
  have hit (x) (d) (v : r x = val d) : Path (tight g r) s x := by
    have u := h.2 x (List.mem_finRange x)
    rw [v] at u
    apply (reach_iff _ _ _).mp
    rw [reach]
    exact ((Bool.and_eq_true _ _).mp u).1
  have real (x) (t : Path (tight g r) s x) : ∃ d, r x = val d ∧ Walk g s x d := by
    induction t with
    | root => exact ⟨_,init,.nil _⟩
    | @step x y _ e ih =>
      obtain ⟨d,v,w⟩ := ih
      simp only [tight,List.mem_filter,v] at e
      cases a : r y <;> cases b : g x y <;> simp [a,b] at e
      obtain ⟨_,k⟩ := e
      exact ⟨_,rfl,k ▸ w.join (.arc b)⟩
  have non (x) : r x ≠ neg := by
    intro e
    have u := h.2 x (List.mem_finRange x)
    simp [e] at u
  have lower {x y w} (e : Walk g x y w) (d) (v : le (r x) d) : le (r y) (d+w) := by
    induction e generalizing d with
    | nil => simpa using v
    | @arc x y w e =>
      cases a : r x with
      | inf => rw [a] at v; contradiction
      | neg => exact (non x a).elim
      | val z =>
        have u := h.2 x (List.mem_finRange x)
        rw [a] at u v
        have m := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp u).2 y (by simp [arcs,e])
        apply mono ((leB_iff _ _).mp m)
        have : z ≤ d := v
        simp [e,this]
    | join _ _ il ir => rw [← add_assoc]; exact ir _ (il d v)
  intro y z
  constructor
  · intro e
    cases a : r y with
    | inf => rw [a] at e; contradiction
    | neg => exact (non y a).elim
    | val d =>
      obtain ⟨t,b,w⟩ := real _ (hit y d a)
      rw [b] at e
      exact ⟨_,e,w⟩
  · rintro ⟨w,k,l⟩
    exact mono (lower l 0 (by rw [init];exact le_rfl)) (by omega)

def certify (g : Input n) (r : Labels n) (s : Fin n) : {l // Exact g l s} :=
  if h : passes g r s then ⟨r,sound h⟩ else ⟨floyd g s,verified g s⟩

def relax (g : Input n) (a : Bucket.Row n) (r : Vector Cost n) (x : Fin n) : Vector Cost n := Id.run do
  let mut d := r
  for y in a x do
    let w := (g x y).getD 0
    d := d.set y (better (d[y]'y.isLt) (add (d[x]'x.isLt) (val w))) y.isLt
  return d
def seed (s : Fin n) : Labels n := fun x => if x = s then val 0 else inf
def dag (g : Input n) (s : Fin n) : Labels n :=
  let a := arcs g
  let r := (topological a).foldl (relax g a) (Vector.ofFn (seed s))
  fun i => r[i]

def rounds (g : Input n) (b : Labels n) : Vector Cost n := Id.run do
  let a := arcs g
  let mut d := Vector.ofFn b
  for _ in [:n-1] do
    d := (List.finRange n).foldl (relax g a) d
  return d

/-- Propagate the last pass's strict improvements downstream. -/
def bellmanFord (g : Input n) (s : Fin n) : Labels n :=
  let a := arcs g
  let d := rounds g (seed s)
  let r := (List.finRange n).foldl (relax g a) d
  let bad := (List.finRange n).filter fun i => r[i]'i.isLt != d[i]'i.isLt
  let seen := (Bucket.dfs a bad).1
  cache fun i => if (seen[i]'i.isLt).isSome then neg else d[i]'i.isLt

def potential (g : Input n) : Fin n → ℤ :=
  let d := rounds g (fun _ => val 0)
  cache fun i => match d[i]'i.isLt with | inf => 0 | val w => w | neg => 0

def key (x y : ℤ × Fin n) : Ordering :=
  if x.1 < y.1 then .lt else if x.1 > y.1 then .gt else compare x.2.val y.2.val

/-- Queue entries use reduced distances. Settled labels use original costs. -/
def dijkstra (g : Input n) (a : Bucket.Row n) (h : Fin n → ℤ) (s : Fin n) : Vector Cost n := Id.run do
  let mut d := Vector.ofFn (seed s)
  let mut q : Std.TreeSet (ℤ × Fin n) key := ∅
  q := q.insert (0,s)
  for _ in [:n] do
    let some (k,x) := q.min? | break
    q := q.erase (k,x)
    let val b := d[x] | break
    for y in a x do
      let w := b + (g x y).getD 0
      if !(leB d[y] w) then
        if let val old := d[y] then q := q.erase (old+h s-h y,y)
        d := d.set y (val w)
        q := q.insert (w+h s-h y,y)
  return d

def feasible (g : Input n) (h : Fin n → ℤ) :=
  let a := arcs g
  (List.finRange n).all fun x => (a x).all fun y => h y ≤ h x + (g x y).getD 0

def johnsonTable (g : Input n) : Table n :=
  let h := cache (potential g)
  let a := cache (arcs g)
  if feasible g h then Vector.ofFn (dijkstra g a h) else table g
@[macro_inline] def johnson (g : Input n) := read (johnsonTable g)

def apsp (g : Input n) : {r : Matrix n // ∀ s, Exact g (r s) s} :=
  let r := johnson g
  if e : ∀ s, passes g (r s) s = true then ⟨r,fun s => sound (e s)⟩
  else ⟨floyd g,verified g⟩
end AlgorithmAnalysis.Closure
