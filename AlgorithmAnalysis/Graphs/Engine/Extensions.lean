module
public import AlgorithmAnalysis.Graphs.Engine.Dijkstra
public import AlgorithmAnalysis.Graphs.Engine.StoerWagner
public import AlgorithmAnalysis.Graphs.Prim.Charges

@[expose] public section

/-! Local symmetry, signed walks under vertex potentials, and the
expression-level cost of both complete programs. -/
namespace SW.Graph
open Finset
open scoped Classical
noncomputable section
variable (G : Graph)

theorem flow_rows (P Q : Side) :
    G.flow P Q =
      ∑ x ∈ range G.n, ∑ y ∈ range G.n, if P x ∧ Q y then G.row x y else 0 := by
  have unfoldRow (x y : ℕ) : (if P x ∧ Q y then G.row x y else 0) =
      ∑ i ∈ range G.m, if G.src i = x then
        (if G.dst i = y then (if P x ∧ Q y then G.wt i else 0) else 0) else 0 := by
    split
    case isTrue h =>
      unfold row flow
      apply sum_congr rfl
      intro i _
      by_cases a : G.src i = x <;> simp [a]
    case isFalse h => simp
  simp_rw [unfoldRow]
  have swapSum (x : ℕ) := sum_comm (s := range G.n) (t := range G.m)
    (f := fun y i => if G.src i = x then
      (if G.dst i = y then (if P x ∧ Q y then G.wt i else 0) else 0) else 0)
  simp_rw [swapSum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := G.valid i (mem_range.mp hi)
  rw [sum_eq_single_of_mem (G.src i) (mem_range.mpr a)]
  · simp [b]
  · intro x _ ne
    simp [Ne.symm ne]

theorem symmetric_iff : G.Symmetric ↔ ∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x := by
  refine ⟨fun h x _ y _ => h (· = x) (· = y),fun h P Q => ?_⟩
  rw [flow_rows,flow_rows, sum_comm (s := range G.n) (t := range G.n)]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  simp only [h x (mem_range.mp hx) y (mem_range.mp hy),and_comm]
end
end SW.Graph

namespace Dijkstra
open Engine SW Nagamochi1992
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
end Dijkstra

namespace Charges
open Engine Nagamochi1992
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem client_peaks : peak fee (greedy .weight) = 6 ∧ peak fee (greedy Engine.path) = 9 ∧
    peak fee (greedy Engine.attach) = 9 ∧ peak fee Dijkstra.dijkstra = 9 ∧
    peak fee SW.stoerWagner = 9 := by decide

theorem generic_fine {G : Network} {s : Memory} (d : Rule) (inp : Input G s) :
    ∃ u t, Bill fee (greedy d) s u t ∧ u ≤ peak fee (greedy d) * time G.n G.m ∧
      Trace d G ∅ (t.realArray "r") (t.natArray "par") (t.nat "x") (t.nat "pen") :=
  within (greedy_spec d inp) le_rfl

theorem sw_fine {G : SW.Graph} {s : Memory} (I : SW.Input G s) (n : 2 ≤ G.n)
    (sym : ∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x) :
    ∃ u t, Bill fee SW.stoerWagner s u t ∧ u ≤ 9 * SW.time G.n G.m ∧ SW.Answer G t :=
  within (SW.spec I n (G.symmetric_iff.mpr sym)) client_peaks.2.2.2.2.le

theorem dijkstra_fine {G : SW.Graph} {s : Memory} (I : SW.Input G s) :
    ∃ u t, Bill fee Dijkstra.dijkstra s u t ∧ u ≤ 9 * Dijkstra.time G.n G.m ∧
      Dijkstra.Exact G.net (Dijkstra.sources s) (t.real "D") (t.realArray "r") (t.natArray "par") :=
  within (Dijkstra.verified I) client_peaks.2.2.2.1.le
end Charges
