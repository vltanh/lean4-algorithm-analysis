module
public import AlgorithmAnalysis.Graphs.Paths.BellmanFord
public import AlgorithmAnalysis.Graphs.Traversal.Rank

/-!
# Shortest and longest paths on a DAG

Scanning the outgoing arcs once in any topological order suffices. The label
at a vertex already bounds the cost of every walk to it when its turn begins.
Negating the arc weights gives the corresponding maximum.
-/

@[expose] public section

namespace AlgorithmAnalysis.Closure
open Scan Search Cost
variable {n : ℕ} {g : Input n} {s y : Fin n} {w : ℤ} {l : List (Fin n)}

theorem Scan.prefix_bound (order : Topo (arcs g) l) (s : Fin n)
    (u : Walk g s y w) :
    ∀ k, l.idxOf y ≤ k → le (scan g (initial s) (l.take k))[y] w := by
  apply along (P := fun x a => ∀ k, l.idxOf x ≤ k →
      le (scan g (initial s) (l.take k))[x] a) _ _ u
  · intro k _
    exact (scan_spec (s := s) g _ _).1 _ _ (by simp [initial, seed, le])
  intro x y a b _ ih e k hk
  have hx : x ∈ l := order.1.mem_iff.mpr (List.mem_finRange x)
  have i := List.idxOf_lt_length_of_mem hx
  have before := order.2 x y (edge_iff.mpr ⟨b, e⟩)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show l.idxOf x + 1 ≤ k by omega)
  rw [List.take_add, List.take_succ_eq_append_getElem i, List.getElem_idxOf,
    List.append_assoc]
  unfold scan
  rw [List.foldl_append]
  exact (scan_spec (s := s) g _ _).2.2 x (by simp) y b e a (ih _ le_rfl)

/-- The extremum is attained whenever the destination is reachable. -/
theorem Scan.one_pass (order : Topo (arcs g) l) (s y : Fin n) :
    let d := scan g (initial s) l
    (d[y] = inf ∧ ¬∃ a, Walk g s y a) ∨
    ∃ a, d[y] = val a ∧ Walk g s y a ∧ ∀ b, Walk g s y b → a ≤ b := by
  intro d
  have bound (b : ℤ) (u : Walk g s y b) : le d[y] b := by
    simpa [d] using prefix_bound order s u l.length List.idxOf_le_length
  rcases (scan_spec g _ l).2.1 (first g s) y with h | ⟨a, h, u⟩
  · refine .inl ⟨h, ?_⟩
    rintro ⟨b, v⟩
    have bad := bound b v
    change d[y] = inf at h
    rw [h] at bad; contradiction
  · refine .inr ⟨a, h, u, ?_⟩
    intro b v
    change d[y] = val a at h
    have low := bound b v
    rw [h] at low
    exact low

theorem Scan.one_pass_exact (order : Topo (arcs g) l) (s : Fin n) :
    Exact g (fun y => (scan g (initial s) l)[y]) s := by
  intro y z
  change le (scan g (initial s) l)[y] z ↔ _
  rcases one_pass order s y with ⟨h, none⟩ | ⟨a, h, u, best⟩
  · rw [h]
    exact ⟨False.elim, fun ⟨b, _, v⟩ => none ⟨b, v⟩⟩
  · rw [h]
    exact ⟨fun bound => ⟨a, bound, u⟩, fun ⟨b, t, v⟩ => (best b v).trans t⟩

/-- The DFS candidate is exact whenever its proposed order passes the topological test. -/
theorem dag_exact (order : Topo (arcs g) (topological (arcs g))) (s : Fin n) :
    Exact g (dag g s) s := one_pass_exact order s

/-- Topological relaxation using the predecessor-set order. -/
def dagShortest (g : Input n) (s : Fin n) : Labels n :=
  let d := scan g (initial s) (sorted (arcs g))
  fun y => d[y]

theorem dagShortest_exact (acyclic : ¬ cycle (arcs g)) (s : Fin n) :
    Exact g (dagShortest g s) s := one_pass_exact ((sorted_iff _).mpr acyclic) s

def negateWeights (g : Input n) : Input n := fun i j => (g i j).map Neg.neg

theorem negate_arcs (g : Input n) : arcs (negateWeights g) = arcs g := by
  funext x
  simp [arcs, negateWeights]

theorem Walk.negate (u : Walk g s y w) : Walk (negateWeights g) s y (-w) := by
  induction u with
  | nil => rw [neg_zero]; exact .nil _
  | arc h => exact .arc (by simp [negateWeights, h])
  | join _ _ a b => rw [neg_add]; exact a.join b

theorem negate_walk_iff :
    Walk (negateWeights g) s y w ↔ Walk g s y (-w) := by
  have invol : negateWeights (negateWeights g) = g := by
    funext i j
    simp [negateWeights, Option.map_map]
  exact ⟨fun u => invol ▸ u.negate, fun u => by simpa using u.negate⟩

/-- A critical-path length for each destination, with `none` for an unreachable vertex. -/
def longestInOrder (g : Input n) (l : List (Fin n)) (s : Fin n) : Fin n → Option ℤ :=
  let d := scan (negateWeights g) (initial s) l
  cache fun y => match d[y] with
    | val a => some (-a)
    | _ => none

theorem longestInOrder_spec (order : Topo (arcs g) l) (s y : Fin n) :
    match longestInOrder g l s y with
    | none => ¬∃ a, Walk g s y a
    | some a => Walk g s y a ∧ ∀ b, Walk g s y b → b ≤ a := by
  have negOrder : Topo (arcs (negateWeights g)) l := by rw [negate_arcs]; exact order
  simp only [longestInOrder, cache_at]
  rcases one_pass negOrder s y with ⟨h, absent⟩ | ⟨a, h, u, best⟩
  · rw [h]
    exact fun ⟨b, v⟩ => absent ⟨-b, v.negate⟩
  · rw [h]
    exact ⟨negate_walk_iff.mp u, fun b v => by have := best _ v.negate; omega⟩

def dagLongest (g : Input n) (s : Fin n) := longestInOrder g (sorted (arcs g)) s

theorem dagLongest_spec (acyclic : ¬ cycle (arcs g)) (s y : Fin n) :
    match dagLongest g s y with
    | none => ¬∃ a, Walk g s y a
    | some a => Walk g s y a ∧ ∀ b, Walk g s y b → b ≤ a :=
  longestInOrder_spec ((sorted_iff _).mpr acyclic) s y

end AlgorithmAnalysis.Closure
