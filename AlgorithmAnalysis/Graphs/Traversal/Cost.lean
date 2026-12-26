module
public import AlgorithmAnalysis.Core.Cost
public import AlgorithmAnalysis.Graphs.Traversal.Accounting

/-! # Work-list costs

The measured result records the fuel consumed by the actual two-bucket loop.
One event is a pop or a nonempty change of level.
-/

@[expose] public section
namespace AlgorithmAnalysis.Bounds
open Bucket

inductive QueueEvent | pop | shift
variable {n : ℕ}

def traverse (G : Net n) (S : List (Fin n)) : Measured QueueEvent (Labels n) :=
  let r := run G S
  ⟨r.1, 2 * (S.length + arcs G) - r.2⟩

/-- The ledger identifies the measured cost with the actual pops and level
changes. Its edge count includes parallel entries at reached vertices. -/
theorem traverse_ledger (G : Net n) (S : List (Fin n)) :
    let r := traverse G S
    ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] r.value p e v j m ∧
      r.cost = p + j ∧ p = S.length + e ∧ e = visited G r.value ∧
      e ≤ arcs G ∧ j ≤ v ∧ v ≤ e ∧ m ≤ p := by
  obtain ⟨p,e,v,j,m,L,pop,edges,le,rev,levels,peak,budget⟩ := accounted G S
  refine ⟨p,e,v,j,m,L,?_,pop,edges,le,levels,rev,peak⟩
  change 2 * (S.length + arcs G) - (run G S).2 = p + j
  omega

/-- Each level change transfers at least one entry from a unit arc. -/
theorem traverse_reached (G : Net n) (S : List (Fin n)) :
    let z := traverse G S
    z.cost ≤ S.length + 2 * visited G z.value ∧
      S.length + 2 * visited G z.value ≤ S.length + 2 * arcs G := by
  obtain ⟨_,_,_,_,_,_,cost,pop,edges,le,levels,rev,_⟩ := traverse_ledger G S
  omega

theorem traverse_spec (G : Net n) (S : List (Fin n)) :
    (traverse G S).Ensures (S.length + 2 * arcs G) (Exact G S) :=
  ⟨(traverse_reached G S).1.trans (traverse_reached G S).2, verified G S⟩

/-- A stack traversal never changes levels. Its event budget therefore counts
only pops, including those for stale copies of a vertex. -/
theorem stack_exact (a : Row n) (S : List (Fin n)) :
    let G : Net n := ⟨a, fun _ => []⟩
    (traverse G S).cost = S.length + visited G (traverse G S).value := by
  intro G
  obtain ⟨_,_,_,_,_,L,cost,pop,edges,_,levels,_,_⟩ := traverse_ledger G S
  have rev := (audit L).2.2.1
  simp [ones, G] at rev
  omega

theorem stack_bound (a : Row n) (S : List (Fin n)) :
    let G : Net n := ⟨a, fun _ => []⟩
    (traverse G S).cost ≤ S.length + arcs G := by
  intro G
  obtain ⟨_, _, _, _, _, _, _, seen, bound, _⟩ := work G S
  rw [stack_exact a S]
  exact Nat.add_le_add_left (seen.ge.trans bound) _

/-- A reachability test on numbered vertices, priced in stack pops. -/
def reaches (a : Row n) (s t : Fin n) :=
  (traverse ⟨a, fun _ => []⟩ [s]).map fun d => d[t].isSome

theorem reaches_spec (a : Row n) (s t : Fin n) :
    (reaches a s t).Ensures (1 + arcs ⟨a, fun _ => []⟩) (· = Search.reach a s t) :=
  ⟨stack_bound a [s], rfl⟩

end AlgorithmAnalysis.Bounds
