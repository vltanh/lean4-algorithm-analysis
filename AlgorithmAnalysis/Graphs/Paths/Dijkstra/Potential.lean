module
public import AlgorithmAnalysis.Graphs.Paths.Dijkstra.Program

/-! Correctness of one distance computation under every compatible signed reweighting. -/

@[expose] public section

namespace AlgorithmAnalysis.Dijkstra
open Engine AlgorithmAnalysis.FlatArcs AlgorithmAnalysis.RAM
variable {F : Graph} {c h : Keys} {u v : ℕ} {L : ℝ}

/-- c is the original, possibly signed, length array. The stored weights
are reduced lengths. They must be nonnegative. -/
def Reweights (F : Graph) (c h : Keys) :=
  ∀ i < F.m, F.wt i = h (F.src i) + c i - h (F.dst i)

inductive SignedWalk (F : Graph) (c : Keys) : ℕ → ℕ → ℝ → Prop
  | nil {u : ℕ} (hu : u < F.n) : SignedWalk F c u u 0
  | snoc {u i : ℕ} {L : ℝ} (hi : i < F.m) (p : SignedWalk F c u (F.src i) L) :
    SignedWalk F c u (F.dst i) (L+c i)

theorem toReduced (e : Reweights F c h) (p : SignedWalk F c u v L) :
    Walk F.net u v (h u + L - h v) := by
  induction p with
  | nil hu => rw [add_zero,sub_self]; exact .nil hu
  | @snoc i L hi _ ih =>
    have E : F.net.edge (F.src i) (F.dst i) (F.wt i) := flat_edge.mpr ⟨i,hi,rfl,rfl,rfl⟩
    have a := ih.snoc E
    rw [e i hi,← add_sub_assoc,← add_assoc,sub_add_cancel,add_assoc] at a
    exact a

theorem fromReduced (e : Reweights F c h) (p : Walk F.net u v L) :
    ∃ z, SignedWalk F c u v z ∧ h u + z = L + h v := by
  induction p with
  | nil hu => exact ⟨0,.nil hu,by simp⟩
  | @snoc v z L w _ edge ih =>
    obtain ⟨l,q,b⟩ := ih
    obtain ⟨i,hi,rfl,rfl,rfl⟩ := flat_edge.mp edge
    refine ⟨_,q.snoc hi,?_⟩
    rw [e i hi,← add_sub_assoc,sub_add_cancel,← add_assoc,← add_assoc,b]

/-- One already computed output works for *every* compatible choice of
potential and signed costs. The source offset is h u. -/
theorem potential {S : Side} {D : ℝ} {r : Keys} {p : Parents} (A : Exact F.net S D r p)
    (e : Reweights F c h) (hv : v < F.n) :
    (r v < D ↔ ∃ u L, S u ∧ SignedWalk F c u v L) ∧
    (r v < D → ∃ u L, S u ∧ SignedWalk F c u v L ∧ h u + L = r v + h v) ∧
    (∀ u L, S u → SignedWalk F c u v L → r v + h v ≤ h u + L) := by
  have hit (sm : r v < D) : ∃ u L, S u ∧ SignedWalk F c u v L ∧ h u + L = r v + h v := by
    obtain ⟨u,s,w⟩ := A.witness _ hv ((A.finite _ hv).mp sm)
    obtain ⟨l,q,b⟩ := fromReduced e w
    exact ⟨u,l,s,q,b⟩
  refine ⟨⟨fun sm => ?_,?_⟩,hit,?_⟩
  · obtain ⟨u,l,s,q,_⟩ := hit sm
    exact ⟨u,l,s,q⟩
  · rintro ⟨u,l,s,q⟩
    exact (A.finite _ hv).mpr ⟨u,_,s,toReduced e q⟩
  intro u l s q
  exact le_sub_iff_add_le.mp (A.shortest u _ _ s (toReduced e q))
end AlgorithmAnalysis.Dijkstra
