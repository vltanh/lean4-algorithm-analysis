module
public import AlgorithmAnalysis.Arithmetic.MatrixTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting undirected spanning trees

Forget the orientation of the parent edges. A shortest path to the root
supplies a parent for every nonroot vertex of a connected graph. In a
tree the resulting connected subgraph must already contain every edge.
-/

@[expose] public section
namespace AlgorithmAnalysis.SpanningTrees
open MatrixTree SimpleGraph Finset
variable {n : ℕ} {f g : Parent n} {i : Fin n}

abbrev Graph (n : ℕ) := SimpleGraph (Option (Fin n))

def graph (f : Parent n) : Graph n :=
  fromEdgeSet (Set.range fun i => s(some i, f i))

theorem adjacent (h : Tree f) (i : Fin n) : (graph f).Adj (some i) (f i) :=
  (fromEdgeSet_adj _).2 ⟨⟨i, rfl⟩, (no_loop (h i)).symm⟩

theorem connected (h : Tree f) : (graph f).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨none, fun v => ?_⟩
  cases v with
  | none => exact Reachable.refl _
  | some i =>
    apply Reachable.symm
    induction h i with
    | @root i e => simpa only [e] using (adjacent h i).reachable
    | @edge i j e _ ih =>
      have p := (adjacent h i).reachable
      rw [e] at p
      exact p.trans ih

theorem tree (h : Tree f) : (graph f).IsTree := by
  have edges : (graph f).edgeSet ⊆ Set.range (fun i => s(some i, f i)) := by
    rw [graph, edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  refine isTree_iff_connected_and_card.mpr ⟨connected h,
    le_antisymm ?_ (connected h).card_vert_le_card_edgeSet_add_one⟩
  have upper := (Nat.card_le_card_of_injective _ (Set.inclusion_injective edges)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
  simpa [Nat.card_eq_fintype_card] using Nat.add_le_add_right upper 1

theorem no_return (h : Reaches f i) : ∀ j, f i = some j → f j ≠ some i := by
  induction h with
  | root h => simp [h]
  | @edge i j h _ ih =>
    intro k e back
    cases Option.some.inj (h.symm.trans e)
    exact ih i back h

theorem unique (h : Tree f) (sub : graph f ≤ graph g) : g = f := by
  have step (i) : g i = f i ∨ ∃ j, some j = f i ∧ g j = some i := by
    obtain ⟨j,e⟩ := ((fromEdgeSet_adj _).mp (sub (adjacent h i))).1
    rcases Sym2.eq_iff.mp e with ⟨u,v⟩ | ⟨u,v⟩
    · cases Option.some.inj u
      exact Or.inl v
    · exact Or.inr ⟨j,u,v⟩
  funext i
  induction h i with
  | @root i e => exact (step i).resolve_right (by simp [e])
  | @edge i j e path ih =>
    apply (step i).resolve_right
    rintro ⟨k,p,q⟩
    cases Option.some.inj (p.trans e)
    exact no_return (.edge e path) j e (ih.symm.trans q)

variable {G : Graph n}

theorem parent_exists (h : G.Connected) (i : Fin n) :
    ∃ p, G.Adj (some i) p ∧ G.dist p none < G.dist (some i) none := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist (some i) none
  cases w with
  | cons a w =>
    rw [Walk.length_cons] at hw
    exact ⟨_, a, (dist_le w).trans_lt (by omega)⟩

theorem orient (h : G.IsTree) : ∃ f, Tree f ∧ graph f = G := by
  choose f hf using parent_exists h.connected
  have paths : Tree f := by
    intro i
    induction i using WellFounded.induction
        (measure (fun i : Fin n => G.dist (some i) none)).wf with
    | h i ih =>
      cases e : f i with
      | none => exact .root e
      | some j =>
        refine Reaches.edge e (ih j ?_)
        change G.dist (some j) none < G.dist (some i) none
        simpa only [e] using (hf i).2
  have sub : graph f ≤ G := by
    apply (fromEdgeSet_le _).mpr
    rintro _ ⟨⟨i, rfl⟩,_⟩
    exact (mem_edgeSet _).mpr (hf i).1
  exact ⟨f, paths, le_antisymm sub ((isTree_iff_minimal_connected.mp h).2 (connected paths) sub)⟩

abbrev Orientation (G : Graph n) := {f : Parent n // Tree f ∧ ∀ i, G.Adj (some i) (f i)}
abbrev Spanning (G : Graph n) := {T : Graph n // T ≤ G ∧ T.IsTree}

def forget (G : Graph n) (p : Orientation G) : Spanning G := by
  refine ⟨graph p.val, (fromEdgeSet_le _).mpr ?_, tree p.property.1⟩
  rintro _ ⟨⟨i, rfl⟩,_⟩
  exact (mem_edgeSet _).mpr (p.property.2 i)

theorem bijective (G : Graph n) : Function.Bijective (forget G) := by
  constructor
  · intro p q eq
    exact Subtype.ext (unique q.property.1 (le_of_eq (congrArg Subtype.val eq.symm)))
  · rintro ⟨T, sub, ht⟩
    obtain ⟨f, paths, rfl⟩ := orient ht
    exact ⟨⟨f, paths, fun i => sub (adjacent paths i)⟩, rfl⟩

variable (R : Type) [CommRing R] (G : Graph n) [DecidableRel G.Adj]

def count := MatrixTree.count fun i p => if G.Adj (some i) p then (1 : R) else 0

theorem count_spec : (count R G).value = (Nat.card (Spanning G) : R) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective G)), Nat.card_eq_fintype_card,
    Fintype.card_subtype, count, MatrixTree.count_spec, ← Finset.sum_boole]
  refine sum_congr rfl fun f _ => ?_
  rw [ite_and, prod_boole]
  simp

theorem count_cost : (count R G).cost = (n-1) * (n * (n + n * (n-1) / 2)) :=
  MatrixTree.count_cost _

end AlgorithmAnalysis.SpanningTrees
