module
public import AlgorithmAnalysis.Graphs.Rules.Traversal
public import AlgorithmAnalysis.Graphs.Traversal.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# From adjacency lists to a relation on the caller's vertices

The equivalence supplies executable indexing. The caller may use any adjacency
lists satisfying `Represents`, including duplicates, or enumerate a decidable
relation with `rows`. Search costs start at the lists.
-/

@[expose] public section

namespace AlgorithmAnalysis.Bounds
open Bucket Search
variable {V : Type} {n : ℕ} {e : V ≃ Fin n} {a : Row n} {r : V → V → Prop}

def Represents (e : V ≃ Fin n) (a : Row n) (r : V → V → Prop) :=
  ∀ x y, e y ∈ a (e x) ↔ r x y

def rows (e : V ≃ Fin n) (r : V → V → Prop) [DecidableRel r] : Row n :=
  cache fun i => (List.finRange n).filter fun j => r (e.symm i) (e.symm j)

theorem rows_spec (e : V ≃ Fin n) (r : V → V → Prop) [DecidableRel r] :
    Represents e (rows e r) r := by
  intro x y
  simp [rows]

theorem Represents.path (h : Represents e a r) (x y : V) :
    Path a (e x) (e y) ↔ Relation.ReflTransGen r x y := by
  constructor
  · intro p
    have lift {j} (q : Path a (e x) j) : Relation.ReflTransGen r x (e.symm j) := by
      induction q with
      | root => rw [e.symm_apply_apply]
      | step _ edge ih =>
        exact ih.tail ((h _ _).mp (by simpa using edge))
    simpa using lift p
  · intro p
    induction p with
    | refl => exact .root
    | tail _ edge ih => exact .step ih ((h _ _).mpr edge)

/-- Boolean point query measured in stack removals. -/
def query (e : V ≃ Fin n) (a : Row n) (x y : V) : Measured QueueEvent Bool :=
  (traverse ⟨a, fun _ => []⟩ [e x]).map fun d => d[e y].isSome

theorem Represents.query_spec (h : Represents e a r) (x y : V) :
    (query e a x y).Ensures (1 + arcs ⟨a, fun _ => []⟩)
      (fun yes => yes = true ↔ Relation.ReflTransGen r x y) := by
  let G : Net n := ⟨a, fun _ => []⟩
  refine ⟨?_, (reach_iff a (e x) (e y)).trans (h.path x y)⟩
  change (traverse G [e x]).cost ≤ 1 + arcs G
  obtain ⟨_, _, _, _, _, _, _, seen, bound, _⟩ := work G [e x]
  rw [stack_exact a [e x]]
  exact Nat.add_le_add_left (seen.ge.trans bound) _

/-- Reachability in Mathlib's simple graph, with no choice of a canonical numbering. -/
theorem simpleGraph_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) (x y : V) :
    (query e (rows e G.Adj) x y).Ensures (1 + arcs ⟨rows e G.Adj, fun _ => []⟩)
      (fun yes => yes = true ↔ G.Reachable x y) := by
  rw [G.reachable_iff_reflTransGen]
  exact (rows_spec e G.Adj).query_spec x y

end AlgorithmAnalysis.Bounds
