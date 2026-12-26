module
public import AlgorithmAnalysis.Graphs.PriorityScan.Offers
public import AlgorithmAnalysis.Graphs.Rules.Heap

/-!
# Maximum reachable seed

An arc from a vertex of key r offers r to its destination. From arbitrary real
seeds, compute at every vertex the largest seed among all its predecessors,
including itself. Boolean seeds specialize this to multisource reachability.
-/

@[expose] public section

namespace AlgorithmAnalysis.Propagation
open Engine AlgorithmAnalysis.RAM Finset Bounds

inductive Path (G : Network) : ℕ → ℕ → Prop
  | nil {x} (hx : x < G.n) : Path G x x
  | step {u x i} (p : Path G u x) (arc : i ∈ G.adj x) : Path G u (G.dst i)

variable {G : Network}

theorem Path.valid {x y} (h : Path G x y) : y < G.n := by
  induction h with
  | nil hx => exact hx
  | step _ arc ih => exact G.valid _ ih _ arc

structure State (G : Network) (X : Finset ℕ) (r : Keys) : Prop where
  pending : ∀ y ∈ X, y < G.n
  lower : ∀ y < G.n, G.seed y ≤ r y
  witness : ∀ y < G.n, ∃ u, Path G u y ∧ r y = G.seed u
  order : ∀ x ∈ X, ∀ y < G.n, y ∉ X → r x ≤ r y
  closed : ∀ x < G.n, x ∉ X → ∀ i ∈ G.adj x, r x ≤ r (G.dst i)

theorem invariant (G : Network) :
    Invariant G .src (fun X r _ => State G X r) where
  init r _ seed := by
    refine ⟨fun _ h => mem_range.mp h, fun y h => (seed y h).ge,
      fun y h => ⟨y, .nil h, seed y h⟩, ?_, ?_⟩
    · exact fun _ _ _ h e => (e (mem_range.mpr h)).elim
    · exact fun _ h e => (e (mem_range.mpr h)).elim
  step {X r p x s q} h hx best batch := by
    have a := offers batch (notMem_erase _ _) (fun key _ => key) (by intros; rfl)
    have settled (y) (hy : y ∉ X.erase x) : s y = r y :=
      ((a.change y).resolve_right (fun e => hy e.1)).1
    have upper (y) (hy : y ∈ X.erase x) : s y ≤ r x := by
      rcases a.change y with e | ⟨_, _, _, _, _, eq⟩
      · exact e.1.le.trans (best _ (mem_of_mem_erase hy))
      exact eq.le
    have past (y) (hy : y < G.n) (out : y ∉ X.erase x) : r x ≤ r y := by
      by_cases e : y = x
      · rw [e]
      exact h.order _ hx _ hy (fun m => out (mem_erase.mpr ⟨e, m⟩))
    refine ⟨fun _ m => h.pending _ (mem_of_mem_erase m),
      fun y hy => (h.lower y hy).trans (a.mono y), ?_, ?_, ?_⟩
    · intro y hy
      rcases a.change y with eq | ⟨_, _, i, arc, rfl, eq⟩
      · exact (h.witness y hy).imp fun _ w => ⟨w.1, eq.1.trans w.2⟩
      obtain ⟨u, path, key⟩ := h.witness x (h.pending _ hx)
      exact ⟨u, .step path arc, eq.trans key⟩
    · exact fun u hu y hy out => (upper u hu).trans ((past y hy out).trans (a.mono y))
    · intro u hu out i arc
      rw [settled u out]
      by_cases e : u = x
      · subst u
        by_cases m : G.dst i ∈ X.erase x
        · exact a.cover i arc m
        exact (past _ (G.valid _ hu _ arc) m).trans (a.mono _)
      exact (h.closed u hu (fun m => out (mem_erase.mpr ⟨e, m⟩)) i arc).trans (a.mono _)

def Maximum (G : Network) (r : Keys) :=
  ∀ y < G.n, (∃ u, Path G u y ∧ r y = G.seed u) ∧ ∀ u, Path G u y → G.seed u ≤ r y

theorem correct {r : Keys} (h : State G ∅ r) : Maximum G r := by
  intro y hy
  refine ⟨h.witness _ hy, ?_⟩
  intro u p
  clear hy
  induction p with
  | nil hu => exact h.lower _ hu
  | step prev arc ih => exact ih.trans (h.closed _ prev.valid (notMem_empty _) _ arc)

theorem verified {m : Memory} (input : Input G m) :
    Within (greedy .src) m (time G.n G.m) fun t => Maximum G (t.realArray "r") :=
  ((invariant G).run input).mono le_rfl fun _ => correct

theorem reachable {r : Keys} (h : Maximum G r) (z : ℝ) {y} (hy : y < G.n) :
    z ≤ r y ↔ ∃ u, z ≤ G.seed u ∧ Path G u y := by
  obtain ⟨⟨u, p, eq⟩, upper⟩ := h y hy
  exact ⟨fun le => ⟨u, le.trans_eq eq, p⟩, fun ⟨v, le, path⟩ => le.trans (upper v path)⟩

end AlgorithmAnalysis.Propagation
