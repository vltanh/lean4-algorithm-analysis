module
public import AlgorithmAnalysis.Graphs.Traversal.Connectivity
public import AlgorithmAnalysis.Graphs.Forests.Forest

@[expose] public section
namespace AlgorithmAnalysis.Search
open Bucket
variable {n m : ℕ}

/-- A directed implication graph, with complementary literal map inv.
Insert both implications of every binary clause. -/
def Model (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) :=
  (∀ i, p (inv i) = !(p i)) ∧ (∀ i, ∀ j ∈ a i, p i = true → p j = true)
instance (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) :
    Decidable (Model a inv p) := by unfold Model; infer_instance

theorem propagate {a : Row n} {inv p} (h : Model a inv p) {i j} (w : Path a i j) :
    p i = true → p j = true := by
  induction w with
  | root => exact id
  | step _ e ih => exact fun t => h.2 _ _ e (ih t)

theorem conflict {a : Row n} {inv : Fin n → Fin n} {i} (c : strong a i (inv i)) :
    ¬ ∃ p, Model a inv p := by
  rintro ⟨p,h⟩
  obtain ⟨u,v⟩ := (strong_iff _ _ _).mp c
  have k : p i = true ↔ p (inv i) = true := ⟨propagate h u,propagate h v⟩
  rw [h.1] at k
  cases p i <;> simp at k

/-- In reverse finishing order, the last of a complementary pair wins.
On failure, independent reachability provides a contradiction certificate. -/
def twoSAT (a : Row n) (inv : Fin n → Fin n) :
    Option (Sum {p // Model a inv p} {i // strong a i (inv i) = true}) :=
  let l := topological a
  let f := kosaraju a
  let pos := cache (fun i => l.idxOf i)
  let rank := cache (fun i => (List.finRange n).foldl
    (fun k j => if f i = f j then min k (pos j) else k) n)
  let p := cache (fun i => decide (rank (inv i) < rank i))
  if h : Model a inv p then some (.inl ⟨p,h⟩)
  else
    let r := strong a
    ((List.finRange n).find? (fun i => r i (inv i))).bind fun i =>
      if e : r i (inv i) then some (.inr ⟨i,e⟩) else none

def bit (c : Fin n → Bool) (i : Fin (n+n)) :=
  if h : i.val < n then c ⟨i.val,h⟩ else !(c ⟨i.val-n,by omega⟩)

theorem same {a : Row n} {c : Fin n → Bool} (h : Proper a c) {i j : Fin (n+n)}
    (e : j ∈ liftParity a i) : bit c i = bit c j := by
  have ne (x y : Fin n) (p : y ∈ a x ∨ x ∈ a y) : c x ≠ c y :=
    p.elim (h _ _) (fun u => (h _ _ u).symm)
  simp only [liftParity,cache_at] at e
  split at e
  next hi =>
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp e
    simp at p
    have k := ne ⟨i.val,hi⟩ x p
    simp [bit,hi]
    cases u : c ⟨i.val,hi⟩ <;> cases v : c x <;> simp_all
  next hi =>
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp e
    simp at p
    have k := ne ⟨i.val-n,by omega⟩ x p
    simp [bit,hi]
    cases u : c ⟨i.val-n,by omega⟩ <;> cases v : c x <;> simp_all

def doubled (a : Row n) (x : Fin n) :=
  reach (liftParity a) ⟨x.val,by omega⟩ ⟨n+x.val,by omega⟩

theorem odd {a : Row n} {x : Fin n} (h : doubled a x) : ¬ ∃ c, Proper a c := by
  rintro ⟨c,p⟩
  have eql {i j} (w : Path (liftParity a) i j) : bit c i = bit c j := by
    induction w with
    | root => rfl
    | step _ e ih => exact ih.trans (same p e)
  have k := eql ((reach_iff _ _ _).mp h)
  simp [bit] at k

def bipartite (a : Row n) :
    Option (Sum {c // Proper a c} {x // doubled a x = true}) :=
  let c := colors a
  if h : Proper a c then some (.inl ⟨c,h⟩)
  else ((List.finRange n).find? (doubled a)).bind fun x =>
    if e : doubled a x then some (.inr ⟨x,e⟩) else none

/-- A trail uses input arc indices, so parallel copies must each occur once. -/
def chain (g : Forest.Graph n m) : Fin n → List (Fin m) → Bool
  | _, [] => true
  | v, e::l => g.x e == v && chain g (g.y e) l
def Euler (g : Forest.Graph n m) (s : Fin n) (l : List (Fin m)) :=
  l.Perm (List.finRange m) ∧ chain g s l = true
instance (g : Forest.Graph n m) (s : Fin n) (l : List (Fin m)) :
    Decidable (Euler g s l) := by unfold Euler; infer_instance

def hierholzer (g : Forest.Graph n m) (s : Fin n) : List (Fin m) := Id.run do
  let mut adj := Vector.replicate n ([] : List (Fin m))
  for i in List.finRange m do adj := adj.set (g.x i) (i::adj[g.x i])
  let mut stack := [((s,none) : Fin n × Option (Fin m))]
  let mut trail := []
  for _ in [:2*m+1] do
    let (x,k)::tail := stack | break
    match adj[x] with
    | [] =>
      stack := tail
      if let some i := k then trail := i::trail
    | e::rest =>
      adj := adj.set x rest
      stack := (g.y e,some e)::stack
  return trail

def trail (g : Forest.Graph n m) (s : Fin n) : Option {l // Euler g s l} :=
  let l := hierholzer g s
  if h : Euler g s l then some ⟨l,h⟩ else none
end AlgorithmAnalysis.Search
