module
public import AlgorithmAnalysis.Graphs.Traversal.Rank

@[expose] public section

/-! # Transitive reduction of a directed acyclic graph

Keep precisely the strict reachability pairs with no vertex strictly
between them. Each retained arc is compulsory in every graph on the same
vertices with the same reachability relation. -/

namespace AlgorithmAnalysis.Search

open Bucket

variable {n : ℕ} {a : Row n} {x y : Fin n}

/-- Compute the closure table once, then test each ordered pair for an
intermediate vertex. The output rows contain no duplicate neighbors. -/
def reduction (a : Row n) : Row n :=
  let r := closure a
  cache fun u => (List.finRange n).filter fun v =>
    decide (u ≠ v ∧ r u v ∧ ¬ ∃ w, u ≠ w ∧ w ≠ v ∧ r u w ∧ r w v)

theorem reduction_nodup (a : Row n) (x : Fin n) : (reduction a x).Nodup := by
  simp only [reduction, cache_at]
  exact (List.nodup_finRange n).filter _

theorem reduction_iff :
    y ∈ reduction a x ↔
      x ≠ y ∧ Path a x y ∧ ¬ ∃ z, x ≠ z ∧ z ≠ y ∧ Path a x z ∧ Path a z y := by
  simp [reduction, closure_iff]

/-- Ignore any initial self-loops when exposing the first arc. -/
theorem Path.first_step (p : Path a x y) (ne : x ≠ y) :
    ∃ z, z ∈ a x ∧ x ≠ z ∧ Path a z y := by
  induction p with
  | root => exact (ne rfl).elim
  | @step u v _ e ih =>
    by_cases h : x = u
    · subst u
      exact ⟨v, e, ne, .root⟩
    obtain ⟨z, edge, nz, q⟩ := ih h
    exact ⟨z, edge, nz, q.step e⟩

/-- Every graph with the same reachability relation contains each arc
selected by the reduction, even if the graph has cycles. -/
theorem reduction_minimal {b : Row n} (same : ∀ u v, Path b u v ↔ Path a u v)
    (h : y ∈ reduction a x) : y ∈ b x := by
  obtain ⟨ne, p, cover⟩ := reduction_iff.mp h
  obtain ⟨z, e, nz, q⟩ := ((same _ _).mpr p).first_step ne
  by_cases eq : z = y
  · exact eq ▸ e
  · exact (cover ⟨z, nz, eq, (same _ _).mp (.step .root e), (same _ _).mp q⟩).elim

theorem reduction_subset (a : Row n) (x : Fin n) : reduction a x ⊆ a x :=
  fun _ e => reduction_minimal (fun _ _ => Iff.rfl) e

theorem Path.number_lt (p : Path a x y) (ne : x ≠ y) (ac : ¬ cycle a) :
    number a x < number a y := by
  apply lt_of_le_of_ne (number_mono p)
  intro eq
  obtain ⟨z, e, _, q⟩ := p.first_step ne
  exact ac ((cycle_iff a).mpr ⟨x, z, e, q.append (number_iff.mp eq).2⟩)

/-- On a DAG, the reduction preserves every reachability query. -/
theorem reduction_path_iff (ac : ¬ cycle a) (x y : Fin n) :
    Path (reduction a) x y ↔ Path a x y := by
  constructor
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih => exact ih.step (reduction_subset _ _ e)
  · intro p
    induction k : number a y - number a x using Nat.strong_induction_on generalizing x y with
    | ind k ih =>
      by_cases eq : x = y
      · subst y
        exact .root
      by_cases m : ∃ z, x ≠ z ∧ z ≠ y ∧ Path a x z ∧ Path a z y
      · obtain ⟨z, xz, zy, u, v⟩ := m
        have l := u.number_lt xz ac
        have r := v.number_lt zy ac
        exact (ih _ (by omega) x z u rfl).append (ih _ (by omega) z y v rfl)
      · exact .step .root (reduction_iff.mpr ⟨eq, p, m⟩)

end AlgorithmAnalysis.Search
