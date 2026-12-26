module
public import AlgorithmAnalysis.Graphs.Traversal.Cost
public import AlgorithmAnalysis.Core.Predicates
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ}
def strong (a : Row n) :=
  let r := reach a
  fun s t => r s t && r t s
theorem strong_iff (a : Row n) (s t : Fin n) :
    strong a s t ↔ Path a s t ∧ Path a t s := by simp [strong,reach_iff]

def cycle (a : Row n) : Bool :=
  let r := reach a
  (List.finRange n).any fun x => (a x).any fun y => r y x
theorem cycle_iff (a : Row n) :
    cycle a ↔ ∃ x y, y ∈ a x ∧ Path a y x := by simp [cycle,reach_iff]

/-- Stop at the first arc for which a stack search finds a return path. -/
def measuredCycle (a : Row n) :=
  Measured.any (fun x => Measured.any (fun y => Bounds.reaches a y x) (a x))
    (List.finRange n)

theorem measuredCycle_spec (a : Row n) :
    let m := arcs ⟨a, fun _ => []⟩
    (measuredCycle a).Ensures (m * (1 + m)) (· = cycle a) := by
  intro m
  have row (x : Fin n) :
      (Measured.any (fun y => Bounds.reaches a y x) (a x)).Ensures ((a x).length * (1+m))
        (· = (a x).any fun y => reach a y x) := by
    simpa only [List.map_const', List.sum_replicate_nat] using Measured.any_spec
      (fun y => Bounds.reaches a y x) (fun y => reach a y x) (fun _ => 1+m)
      (fun y => Bounds.reaches_spec a y x) (a x)
  have all := Measured.any_spec _ _ _ row (List.finRange n)
  rw [List.sum_map_mul_right (List.finRange n) (fun x => (a x).length) (1+m)] at all
  exact all

def reverse (a : Row n) : Row n := Id.run do
  let mut b := Vector.replicate n ([] : List (Fin n))
  for x in List.finRange n do
    for y in a x do b := b.set y (x::b[y])
  return fun x => b[x]

/-- Every outgoing arc becomes exactly one enter event. The first visit
also schedules an exit. The root order is explicit. -/
def finish (a : Row n) (roots : List (Fin n)) : List (Fin n) × (Fin n → ℕ) := Id.run do
  let mut ids := Vector.replicate n n
  let mut post := []
  let fuel := 2*n+((List.finRange n).map (fun i => (a i).length)).sum+1
  for r in roots do
    if ids[r] != n then continue
    let mut q := [(r,false)]
    for _ in [:fuel] do
      let (x,exit)::tail := q | break
      q := tail
      if exit then post := x :: post
      else if ids[x] == n then
        ids := ids.set x r.val
        q := (a x).map (fun y => (y,false)) ++ (x,true)::q
  return (post,fun i => ids[i])

def components (a : Row n) := (finish a (List.finRange n)).2
def topological (a : Row n) := (finish a (List.finRange n)).1
def kosaraju (a : Row n) := (finish (reverse a) (topological a)).2

inductive Event (n : ℕ)
  | enter (x : Fin n)
  | arc (x y : Fin n)
  | leave (x : Fin n)
  | resume (x y : Fin n)

/-- Iterative Tarjan. A tree edge propagates lowlink on return. Edges to
vertices still on the active stack use discovery time. -/
def tarjan (a : Row n) : Fin n → ℕ := Id.run do
  let mut pre := Vector.replicate n n
  let mut low := pre
  let mut comp := pre
  let mut active : List (Fin n) := []
  let mut time := 0
  let mut q := (List.finRange n).map Event.enter
  for _ in [:4*n+((List.finRange n).map (fun i => (a i).length)).sum+1] do
    let e::tail := q | break
    q := tail
    match e with
    | .enter x =>
      if pre[x] == n then
        pre := pre.set x time
        low := low.set x time
        time := time+1
        active := x::active
        q := (a x).map (Event.arc x) ++ Event.leave x :: q
    | .arc x y =>
      if pre[y] == n then q := .enter y :: .resume x y :: q
      else if comp[y] == n then low := low.set x (min low[x] pre[y])
    | .resume x y => low := low.set x (min low[x] low[y])
    | .leave x =>
      if pre[x] == low[x] then
        for _ in [:n] do
          let y::rest := active | break
          active := rest
          comp := comp.set y x.val
          if x = y then break
  return fun i => comp[i]

def partition (l : Fin n → ℕ) (x y : Fin n) := decide (l x = l y)
def checkedSCC (a : Row n) (l : Fin n → ℕ) :=
  let r := strong a
  if ∀ x y, partition l x y = r x y then partition l else r

theorem scc_verified (a : Row n) (l : Fin n → ℕ) (x y : Fin n) :
    checkedSCC a l x y ↔ Path a x y ∧ Path a y x := by
  rw [← strong_iff]
  unfold checkedSCC
  split
  next e => rw [e]
  next => rfl

def Topo (a : Row n) (l : List (Fin n)) :=
  l.Perm (List.finRange n) ∧ ∀ x, ∀ y ∈ a x, l.idxOf x < l.idxOf y
instance (a : Row n) (l : List (Fin n)) : Decidable (Topo a l) := by unfold Topo; infer_instance
def order (a : Row n) : Option {l // Topo a l} :=
  let l := topological a
  if h : Topo a l then some ⟨l,h⟩ else none

theorem Topo.acyclic {a : Row n} {l : List (Fin n)} (h : Topo a l) : ¬ cycle a := by
  intro c
  obtain ⟨x,y,e,p⟩ := (cycle_iff a).mp c
  have z : l.idxOf y ≤ l.idxOf x := by
    clear e
    induction p with
    | root => exact le_rfl
    | step _ f ih => exact ih.trans (h.2 _ _ f).le
  exact (h.2 _ _ e).not_ge z

/-- Parity lift. Even and odd copies use separate indices. -/
def liftParity (a : Row n) : Row (n+n) :=
  let b := cache fun i => (List.finRange n).filter (fun j => i ∈ a j)
  cache fun i => if h : i.val < n then
      (a ⟨i,h⟩ ++ b ⟨i,h⟩).map fun j => ⟨n+j.val,by omega⟩
    else
      (a ⟨i.val-n,by omega⟩ ++ b ⟨i.val-n,by omega⟩).map fun j => ⟨j.val,by omega⟩
def colors (a : Row n) :=
  let f := components (liftParity a)
  fun x : Fin n => decide (f ⟨x.val,by omega⟩ < f ⟨n+x.val,by omega⟩)
def Proper (a : Row n) (c : Fin n → Bool) := ∀ x, ∀ y ∈ a x, c x ≠ c y
instance (a : Row n) (c : Fin n → Bool) : Decidable (Proper a c) := by unfold Proper; infer_instance

end AlgorithmAnalysis.Search
