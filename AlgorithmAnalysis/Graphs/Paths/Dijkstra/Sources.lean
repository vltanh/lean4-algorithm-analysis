module
public import AlgorithmAnalysis.Graphs.Paths.Dijkstra.Distances
public import AlgorithmAnalysis.Graphs.PriorityScan.Load

@[expose] public section
/-! From a finite initial cost vector to actual multisource distances.
The strict cap is computed from the input and no reachability assumption
is made, even on the source set. -/
namespace AlgorithmAnalysis.Dijkstra
open Engine AlgorithmAnalysis.RAM AlgorithmAnalysis.RAM.Program Function Finset
open scoped Classical
noncomputable section
def setSeeds (G : Network) (S : AlgorithmAnalysis.FlatArcs.Side) (D : ℝ) : Network :=
  { G with seed := fun y => if S y then 0 else D }
variable {G : Network} {S : AlgorithmAnalysis.FlatArcs.Side} {D W : ℝ} {r : Keys} {p : Parents}

theorem walk_same {u v L} : Walk (setSeeds G S D) u v L ↔ Walk G u v L := by
  constructor <;> intro h <;> induction h with
  | nil h => exact .nil h
  | snoc _ e ih => exact ih.snoc e

def reachable (G : Network) (S : AlgorithmAnalysis.FlatArcs.Side) (v : ℕ) := ∃ u L, S u ∧ Walk G u v L

structure Exact (G : Network) (S : AlgorithmAnalysis.FlatArcs.Side) (D : ℝ) (r : Keys) (p : Parents) : Prop where
  source : ∀ v < G.n, S v → r v = 0
  absent : ∀ v < G.n, r v = D ↔ ¬reachable G S v
  finite : ∀ v < G.n, r v < D ↔ reachable G S v
  witness : ∀ v < G.n, reachable G S v → ∃ u, S u ∧ Walk G u v (r v)
  shortest : ∀ u v L, S u → Walk G u v L → r v ≤ L
  tight : ∀ v < G.n, reachable G S v → ¬S v →
    reachable G S (p v) ∧ ∃ w, G.edge (p v) v w ∧ r v = r (p v) + w
  acyclic : ∃ d : ℕ → ℕ, ∀ v < G.n, reachable G S v → ¬S v → d v < d (p v)

set_option maxHeartbeats 1000000 in
theorem exact_of_seeded (N : Nonneg G) (U : Upper G W)
    (cap : (G.n : ℝ)*W + W < D) (H : Inv (setSeeds G S D) ∅ r p) : Exact G S D r p := by
  have pos : 0 < D := lt_of_le_of_lt (add_nonneg (mul_nonneg (Nat.cast_nonneg _) U.1) U.1) cap
  have source (v) (hv : v < G.n) (h : S v) : r v = 0 := by
    obtain ⟨u,L,P,e,_⟩ := H.attain _ hv
    have l := Walk.nonneg N (walk_same.mp P)
    have le := H.initial v hv
    simp [setSeeds,h] at le
    refine le_antisymm le ?_
    rw [e]
    exact add_nonneg (by simp only [setSeeds]; split <;> first | exact pos.le | exact le_rfl) l
  have hit (v) (hv : v < G.n) (small : r v < D) :
      (∃ u, S u ∧ Walk G u v (r v)) ∧ r v ≤ (G.n : ℝ)*W := by
    obtain ⟨u,L,P,e,b⟩ := H.attain _ hv
    have l := Walk.nonneg N (walk_same.mp P)
    have h : S u := by
      by_contra h
      simp [setSeeds,h] at e
      exact small.not_ge (e.symm ▸ (le_add_of_nonneg_right l : D ≤ D + L))
    simp [setSeeds,h] at e
    rw [e]
    exact ⟨⟨u,h,walk_same.mp P⟩,by simpa [setSeeds] using b W U⟩
  have close (u v w) (e : G.edge u v w) (hr : r u < D) : r v < D :=
    lt_of_le_of_lt ((H.bellman _ _ _ ⟨e.1,notMem_empty _⟩ e).trans
      (add_le_add (hit _ e.1 hr).2 (U.2 u v w e))) cap
  have finite (v) (hv : v < G.n) : r v < D ↔ reachable G S v := by
    constructor
    · intro h; obtain ⟨u,t,w⟩ := (hit _ hv h).1; exact ⟨u,_,t,w⟩
    rintro ⟨u,L,hu,P⟩
    clear hv
    induction P with
    | nil h => rw [source _ h hu]; exact pos
    | snoc _ e ih => exact close _ _ _ e ih
  have diff (v) (hv : v < G.n) (h : reachable G S v) (nv : ¬S v) :
      r v ≠ (setSeeds G S D).seed v := by
    simpa [setSeeds,nv] using ((finite v hv).mpr h).ne
  refine ⟨source,?_,finite,fun v hv h => (hit _ hv ((finite v hv).mpr h)).1,?_,?_,?_⟩
  · intro v hv
    have le : r v ≤ D := (H.initial v hv).trans (by simp only [setSeeds]; split <;> first | exact pos.le | exact le_rfl)
    rw [← finite v hv,not_lt]
    exact ⟨fun e => e.ge,le_antisymm le⟩
  · intro u v L h w
    have e := H.lower (walk_same.mpr w)
    simpa [setSeeds,h] using e
  · intro v hv h nv
    obtain ⟨d,w,e,k⟩ := H.parent _ hv (diff v hv h nv)
    have le : r (p v) ≤ r v := k.symm ▸ le_add_of_nonneg_right (N _ _ _ e)
    exact ⟨(finite _ d.1).mp (le.trans_lt ((finite _ hv).mpr h)),w,e,k⟩
  · obtain ⟨d,h⟩ := H.acyclic
    exact ⟨d,fun v hv h' nv => (h v ⟨hv,notMem_empty _⟩).2 (diff v hv h' nv)⟩

theorem flat_edge {F : AlgorithmAnalysis.FlatArcs.Graph} {u v w} : F.net.edge u v w ↔
    ∃ i < F.m, F.src i = u ∧ F.dst i = v ∧ F.wt i = w := by
  constructor
  · rintro ⟨_,i,hi,e,t⟩
    obtain ⟨a,b⟩ := F.mem_adj hi
    exact ⟨i,a,b,e,t⟩
  rintro ⟨i,h,rfl,rfl,rfl⟩
  refine ⟨(F.valid _ h).1,i,?_,rfl,rfl⟩
  change i ∈ F.adj (F.src i) F.m
  generalize F.m = m at h ⊢
  induction m with
  | zero => omega
  | succ j ih =>
    rw [AlgorithmAnalysis.FlatArcs.Graph.adj]
    by_cases e : i = j
    · subst j; simp
    split
    · exact List.mem_cons_of_mem _ (ih (by omega))
    exact ih (by omega)

theorem flat_pos (F : AlgorithmAnalysis.FlatArcs.Graph) : Nonneg F.net := by
  intro u v w e
  obtain ⟨i,h,_,_,rfl⟩ := flat_edge.mp e
  exact F.pos _ h

end
end AlgorithmAnalysis.Dijkstra
