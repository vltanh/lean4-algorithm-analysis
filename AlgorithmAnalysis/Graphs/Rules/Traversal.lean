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

theorem traverse_ledger (G : Net n) (S : List (Fin n)) :
    let r := traverse G S
    ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] r.value p e v j m ∧
      r.cost = p + j ∧ r.cost ≤ 2 * (S.length + arcs G) := by
  let z : Labels n := Vector.replicate n none
  have init : rest G z = arcs G := by
    rw [arcs, ← List.sum_toFinset _ (List.nodup_finRange n)]
    have a : (List.finRange n).toFinset = Finset.univ := by ext; simp
    simp [a, rest, z]
  have bound : credits G z S [] ≤ 2 * (S.length + arcs G) := by simp [credits, init]
  obtain ⟨p, e, v, j, m, l, cost⟩ := account bound 0
  refine ⟨p, e, v, j, m, l, ?_, Nat.sub_le _ _⟩
  change 2 * (S.length + arcs G) - (loop G _ 0 z S []).2 = p + j
  omega

theorem traverse_spec (G : Net n) (S : List (Fin n)) :
    (traverse G S).Ensures (2 * (S.length + arcs G)) (Exact G S) := by
  obtain ⟨_, _, _, _, _, _, _, bound⟩ := traverse_ledger G S
  exact ⟨bound, verified G S⟩

/-- A stack traversal never changes levels. Its event budget therefore counts
only pops, including those for stale copies of a vertex. -/
theorem stack_exact (a : Row n) (S : List (Fin n)) :
    let G : Net n := ⟨a, fun _ => []⟩
    (traverse G S).cost = S.length + visited G (traverse G S).value := by
  intro G
  obtain ⟨p, e, v, j, m, l, eq, _⟩ := traverse_ledger G S
  obtain ⟨pop, edges, rev, levels, _⟩ := audit l
  simp [ones, G] at rev
  have zero : j = 0 := Nat.eq_zero_of_le_zero (levels.trans rev.le)
  have visits : e = visited G (traverse G S).value := by
    have both : visited G (traverse G S).value + rest G (traverse G S).value =
        rest G (Vector.replicate n none) := by
      unfold visited rest
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp
      split <;> simp
    exact Nat.add_right_cancel (edges.trans both.symm)
  simp [eq, zero, pop, visits]

end AlgorithmAnalysis.Bounds
