module
public import AlgorithmAnalysis.Advanced.Indegree
public meta import AlgorithmAnalysis.Advanced.Indegree
public import AlgorithmAnalysis.Graphs.Traversal.Elimination
public meta import AlgorithmAnalysis.Graphs.Traversal.Elimination

/-! # How many candidates does a scheduler inspect?

An arc points from a prerequisite to its dependent. Repeated scans look
for the first available job in index order. One source test can inspect
many arcs. A FIFO queue charges counter operations and queue events.
-/

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Search

namespace Schedule
def free : Bucket.Row 4 := fun _ => []
def blocked : Bucket.Row 4 := fun i => [i]

#eval Kahn.measured free
#eval Kahn.measured blocked
#eval Kahn.measured (Kahn.descending 4)

#guard (Kahn.measured free).cost == 4
#guard (Kahn.measured blocked).cost == 4
#guard (Kahn.measured blocked).value.2 == [0,1,2,3]
#guard (Kahn.measured (Kahn.descending 4)).cost == 10
#guard (Kahn.measured (Kahn.descending 4)).value.1 == [3,2,1,0]

/-- A topological schedule and its test budget for any acyclic input. -/
theorem schedule {n : ℕ} (a : Bucket.Row n) (h : ¬ cycle a) :
    (Kahn.measured a).Ensures (n * (n+1) / 2) (fun r => Topo a r.1) := by
  obtain ⟨cost, eq⟩ := Kahn.measured_spec a
  exact ⟨cost, by rw [eq]; exact (kahn_iff a).mpr h⟩

/-- For a partial schedule, use the remaining jobs as the size measure. -/
theorem remaining {n : ℕ} (a : Bucket.Row n) (rounds : ℕ) (s : Kahn.State n) :
    (Measured.eliminate (Kahn.step a) rounds s).cost ≤
      s.1.length * (s.1.length + 1) / 2 :=
  Measured.eliminate_bound (Kahn.step a) (fun t => t.1.length)
    (Kahn.step_bound a) rounds s

/-- No smaller uniform budget covers all inputs of this size. -/
theorem minimum (n b : ℕ) (covers : ∀ a : Bucket.Row n, (Kahn.measured a).cost ≤ b) :
    n * (n+1) / 2 ≤ b := by
  rw [← Kahn.measured_sharp]
  exact covers _

/-- Jobs 0 and 2 can start immediately. Job 3 blocks itself and job 4. -/
def workshop : Bucket.Row 5
  | 0 => [1,1]
  | 3 => [3,4]
  | _ => []

#eval Kahn.measured workshop
#eval Indegree.solve workshop
#guard (Kahn.measured workshop).value == ([0,1,2], [3,4])
#guard (Kahn.measured workshop).cost == 5
#guard (Indegree.solve workshop).1 == [0,2,1]
#guard (Indegree.solve workshop).2 == 22
#guard (Indegree.solve (Kahn.descending 4)).2 == 28

/-- Different tie rules can reorder the emitted jobs. -/
theorem same_jobs {n : ℕ} (a : Bucket.Row n) :
    (Indegree.solve a).1.Perm (Kahn.measured a).value.1 := by
  rw [(Kahn.measured_spec a).2]
  exact (Indegree.account a).1

/-- A full schedule exhausts the counter and queue budget. -/
theorem full_work {n : ℕ} (a : Bucket.Row n) :
    (Indegree.solve a).2 = 4*n + 2*(Indegree.edges a (List.finRange n)).length ↔
      Topo a (Indegree.solve a).1 :=
  (Indegree.tight_iff a).trans (Indegree.topo_iff a).symm

end Schedule
