module
public import AlgorithmAnalysis.Core.Joint
public import Mathlib.Tactic.DeriveFintype
public import AlgorithmAnalysis.Graphs.Rules.Reachability

/-!
# Directed edge lists

The input contains one ordered pair per arc. The rows preserve the
given order, parallel arcs and loops. Building charges a row insertion
per arc and querying charges a stack pop per request. Array allocation
and access have no separate charge in this model.
-/

@[expose] public section
namespace AlgorithmAnalysis.EdgeList
open Bounds Bucket
variable {n : ℕ}

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

inductive Work | insert | pop
  deriving DecidableEq, Repr, Fintype

inductive Insertion | entry

def table : Edges n → Measured Insertion (Vector (List (Fin n)) n)
  | [] => pure (Vector.replicate n [])
  | (x,y)::es => do
    let v ← table es
    Measured.tick Insertion (v.set x (y :: v[x.val]))

def rows (es : Edges n) : Row n := fun i => (table es).value[i.val]

theorem table_cost (es : Edges n) : (table es).cost = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [table, ih]

@[simp] theorem rows_nil (x : Fin n) : rows [] x = [] := by
  simp [rows, table]

theorem rows_cons (es : Edges n) (u v x : Fin n) :
    rows ((u,v)::es) x = if x = u then v :: rows es x else rows es x := by
  by_cases h : x = u
  · subst x
    simp [rows, table]
  · simp [rows, table, h, Ne.symm h, Fin.val_inj]

theorem rows_filter (es : Edges n) (x : Fin n) :
    rows es x = (es.filter fun e => e.1 = x).map Prod.snd := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    by_cases h : x = u
    · subst u; simp [rows_cons, ih]
    · simp [rows_cons, h, Ne.symm h, ih]

theorem represents (es : Edges n) :
    Represents (Equiv.refl _) (rows es) (fun x y => (x,y) ∈ es) := by
  intro x y
  simp [rows_filter]

theorem arc_count (es : Edges n) :
    arcs ⟨rows es, fun _ => []⟩ = es.length := by
  unfold arcs degree
  simp only [List.length_nil, Nat.add_zero]
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have next (x : Fin n) :
        (rows ((u,v)::es) x).length = (rows es x).length + if x = u then 1 else 0 := by
      simp only [rows_cons]
      split <;> simp
    have unit : ((List.finRange n).map fun x => if x = u then 1 else 0).sum = 1 := by
      rw [List.sum_map_eq_nsmul_single u _ (fun x h _ => by simp [h]),
        List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange u)]
      simp
    simp only [next, List.sum_map_add, unit, ih, List.length_cons]

/-- A path can use no edges, so every vertex reaches itself. -/
abbrev Path (es : Edges n) := Relation.ReflTransGen (fun x y => (x,y) ∈ es)

def reachable (es : Edges n) (x y : Fin n) : Measured QueueEvent Bool :=
  query (Equiv.refl _) (rows es) x y

theorem reachable_spec (es : Edges n) (x y : Fin n) :
    (reachable es x y).Ensures (1 + es.length) (fun yes => yes = true ↔ Path es x y) := by
  have h := (represents es).query_spec x y
  rw [arc_count] at h
  exact h

/-- Build the rows once and answer the requests in their given order. -/
def batch (es : Edges n) (qs : List (Fin n × Fin n)) : Joint Work (List Bool) := do
  let v ← Joint.atEvent .insert (table es)
  Joint.atEvent .pop (Measured.batch
    (fun p => query (Equiv.refl _) (fun i => v[i.val]) p.1 p.2) qs)

theorem batch_exact (es : Edges n) (qs : List (Fin n × Fin n)) :
    let run := batch es qs
    run.value = qs.map (fun p => (reachable es p.1 p.2).value) ∧
      run.cost .insert = es.length ∧
      run.cost .pop = (qs.map fun p => (reachable es p.1 p.2).cost).sum := by
  have h := Measured.batch_exact (fun p => reachable es p.1 p.2) qs
  simp [batch, Joint.atEvent, table_cost]
  exact h

theorem batch_spec (es : Edges n) (qs : List (Fin n × Fin n)) :
    let run := batch es qs
    run.cost .insert = es.length ∧ run.cost .pop ≤ qs.length * (1 + es.length) ∧
      List.Forall₂ (fun p yes => yes = true ↔ Path es p.1 p.2) qs run.value := by
  have one := Measured.batch_spec (fun p => reachable es p.1 p.2) qs (fun _ => 1+es.length)
    (fun p yes => yes = true ↔ Path es p.1 p.2) (fun p _ => reachable_spec es p.1 p.2)
  obtain ⟨vals,setup,pops⟩ := batch_exact es qs
  obtain ⟨ans,count⟩ := Measured.batch_exact (fun p => reachable es p.1 p.2) qs
  refine ⟨setup, ?_, ?_⟩
  · rw [pops, ← count]
    simpa using one.1
  · rw [vals, ← ans]
    exact one.2

end AlgorithmAnalysis.EdgeList
