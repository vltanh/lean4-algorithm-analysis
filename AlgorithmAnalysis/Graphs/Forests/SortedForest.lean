module
public import AlgorithmAnalysis.Graphs.Forests.Disjoint
public import AlgorithmAnalysis.Sequences.Ordering
public import AlgorithmAnalysis.Core.Joint
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Kruskal with measured sorting and representative lookups

The sorted keys pair each integer weight with its edge index. An equal
weight class therefore keeps its input order, including parallel edges.
The counters charge key comparisons and parent table reads separately.
-/

@[expose] public section
namespace AlgorithmAnalysis.SortedForest
variable {n m : ℕ} (g : Forest.Graph n m)

inductive Work | compare | read
  deriving DecidableEq, Fintype

def key (i : Fin m) : ℤ ×ₗ Fin m := toLex (g.w i,i)

def sort := (Ordering.mergeSort ((List.finRange m).map (key g))).map
  (List.map fun a => (ofLex a).2)

def kruskal :=
  (Joint.atEvent Work.compare (sort g)).bind fun order =>
    Joint.atEvent Work.read (Disjoint.select g order (Disjoint.empty _))

/-- Stable sorting leaves the complete list of edges at a fixed weight in index order. -/
theorem ordered_ties (w : ℤ) :
    (Forest.ordered g).filter (fun i => decide (g.w i = w)) =
      (List.finRange m).filter (fun i => decide (g.w i = w)) := by
  let p := fun i => decide (g.w i = w)
  have perm : (Forest.ordered g).Perm (List.finRange m) := List.mergeSort_perm _ _
  have sub : ((List.finRange m).filter p).Sublist (Forest.ordered g) := by
    apply List.sublist_mergeSort (by simp; intros; omega) (by simp; intros; omega)
    · apply List.pairwise_filter.mpr
      apply List.pairwise_of_forall_sublist
      simp only [p, decide_eq_true_eq]
      intros
      omega
    · exact List.filter_sublist
  have keep := sub.filter p
  rw [List.filter_filter] at keep
  simp only [Bool.and_self] at keep
  exact (keep.eq_of_length (perm.filter p).length_eq.symm).symm

theorem ordered_keys :
    Ordering.Ordered ((List.finRange m).map (key g)) ((Forest.ordered g).map (key g)) := by
  have perm : (Forest.ordered g).Perm (List.finRange m) := List.mergeSort_perm _ _
  have sorted : (Forest.ordered g).Pairwise (fun i j => g.w i ≤ g.w j) := by
    apply List.Pairwise.imp (fun h => of_decide_eq_true h)
    exact List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  refine ⟨perm.map _, List.pairwise_map.mpr ?_⟩
  apply List.pairwise_of_forall_sublist
  intro i j h
  refine Prod.Lex.le_iff'.mpr ⟨sorted.forall_sublist h, ?_⟩
  change g.w i = g.w j → i ≤ j
  intro tie
  have same := h.filter (fun k => decide (g.w k = g.w i))
  rw [ordered_ties] at same
  simp only [List.filter_cons, tie, decide_true, ite_true, List.filter_nil] at same
  exact ((List.pairwise_le_finRange m).filter _).forall_sublist same

theorem sort_spec :
    (sort g).value = Forest.ordered g ∧
      (sort g).cost + 2 ^ Nat.clog 2 m ≤ m * Nat.clog 2 m + 1 := by
  have eq := (Ordering.mergeSort_spec _).2.unique (ordered_keys g)
  refine ⟨?_,?_⟩
  · simp [sort, Measured.map, eq, List.map_map, Function.comp_def, key]
  · simpa only [sort, Measured.map, List.length_map, List.length_finRange] using
      Ordering.mergeSort_comparisons ((List.finRange m).map (key g))

/-- Each coordinate recovers the cost of its own phase on the reference order. -/
theorem kruskal_events :
    (kruskal g).cost .compare = (sort g).cost ∧
    (kruskal g).cost .read =
      (Disjoint.select g (Forest.ordered g) (Disjoint.empty _)).cost := by
  simp [kruskal, Joint.bind, Joint.atEvent, (sort_spec g).1]

theorem kruskal_spec :
    let z := kruskal g
    z.value = Forest.kruskal g ∧ Forest.Spanning g z.value ∧
    (∀ q, Forest.Spans g q → ∀ b, Forest.heavy g b z.value ≤ Forest.heavy g b q) ∧
    z.cost .compare + 2 ^ Nat.clog 2 m ≤ m * Nat.clog 2 m + 1 ∧
    z.cost .read ≤ 2 * m * (1 + Nat.log 2 n) := by
  obtain ⟨eq,cmp⟩ := sort_spec g
  obtain ⟨reads,edge,span,minimal⟩ := Disjoint.kruskal_spec g
  simp [kruskal, Joint.bind, Joint.atEvent, eq]
  exact ⟨edge,span,minimal,cmp,reads⟩

def budget (n m : ℕ) : Work → ℕ
  | .compare => m * Nat.clog 2 m + 1 - 2 ^ Nat.clog 2 m
  | .read => 2 * m * (1 + Nat.log 2 n)

/-- A monotone charge can combine the counters after the run. -/
theorem kruskal_charge (f : (Work → ℕ) → ℕ) (hf : Monotone f) :
    f (kruskal g).cost ≤ f (budget n m) := by
  obtain ⟨_,_,_,cmp,reads⟩ := kruskal_spec g
  apply hf
  intro i
  cases i with
  | compare => simp only [budget]; omega
  | read => exact reads

theorem kruskal_price (w : Work → ℕ) :
    Profile.price w (kruskal g).cost ≤
      w .compare * (m * Nat.clog 2 m + 1 - 2 ^ Nat.clog 2 m) +
      w .read * (2 * m * (1 + Nat.log 2 n)) := by
  have all : (Finset.univ : Finset Work) = {.compare, .read} := by
    ext i; cases i <;> simp
  simpa [Profile.price, all, budget] using kruskal_charge g _ (Profile.price_mono w)

end AlgorithmAnalysis.SortedForest
