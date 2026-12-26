module
public import AlgorithmAnalysis.Graphs.Traversal.Rank

@[expose] public section

/-! # Tight all-sources traversal bounds

An adjacency list contributes once for each source that can reach it.
This gives an equality criterion even for mixed zero and unit arc costs. -/

namespace AlgorithmAnalysis.Bucket

open Finset
variable {n : ℕ}

/-- Total removals for separate searches from each vertex. -/
def allPops (G : Net n) : ℕ := n + ∑ i : Fin n, visited G (run G [i]).1

theorem allPops_work (G : Net n) :
    ∃ p e v j q : Fin n → ℕ,
      (∀ i, Ledger G 0 (Vector.replicate n none) [i] [] (run G [i]).1
        (p i) (e i) (v i) (j i) (q i) ∧ e i = visited G (run G [i]).1 ∧
        j i ≤ v i ∧ v i ≤ e i ∧ q i ≤ p i) ∧
      ∑ i, p i = allPops G ∧ allPops G ≤ n * (1 + arcs G) := by
  choose p e v j q h using fun i : Fin n => work G [i]
  have row (i : Fin n) : p i = 1 + visited G (run G [i]).1 :=
    (h i).2.1.trans (congrArg (1 + ·) (h i).2.2.1)
  have eq : ∑ i, p i = allPops G := by simp [row, sum_add_distrib, allPops]
  refine ⟨p, e, v, j, q, ?_, eq, ?_⟩
  · intro i
    obtain ⟨l, _, b, _, u, w, r, _⟩ := h i
    exact ⟨l, b, w, u, r⟩
  · rw [← eq]
    calc
      _ ≤ ∑ _ : Fin n, (1 + arcs G) := sum_le_sum fun i _ =>
        (h i).2.1.le.trans (Nat.add_le_add_left (h i).2.2.2.1 1)
      _ = _ := by simp

/-- Attaining the upper bound requires every source to reach every vertex
of positive outdegree. Whether a search visits a sink does not affect the
number of removals caused by scanning that sink. -/
theorem allPops_eq_iff (G : Net n) :
    allPops G = n * (1 + arcs G) ↔
      ∀ i x, degree G x ≠ 0 → ∃ k, Walk G [i] x k := by
  let f (i x : Fin n) := if (run G [i]).1[x] = none then 0 else degree G x
  have le (i : Fin n) : ∀ x ∈ univ, f i x ≤ degree G x := by
    intro x _
    unfold f
    split <;> simp
  have tot : arcs G = ∑ x, degree G x := by
    rw [arcs, ← List.sum_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext
    simp
  have bound : ∀ i ∈ univ, ∑ x, f i x ≤ ∑ x, degree G x := fun i _ => sum_le_sum (le i)
  have sum : n * (1 + arcs G) = n + ∑ _ : Fin n, ∑ x, degree G x := by
    simp [Nat.mul_add, tot]
  change n + ∑ i, ∑ x, f i x = _ ↔ _
  rw [sum, Nat.add_left_cancel_iff, sum_eq_sum_iff_of_le bound]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [sum_eq_sum_iff_of_le (le i)]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro x
  have w := verified G [i]
  constructor
  · intro h pos
    unfold f at h
    split at h
    next => exact (pos h.symm).elim
    next ne =>
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr ne)
      exact ⟨k, w.1 x k e⟩
  · intro h
    by_cases z : degree G x = 0
    · simp [f, z]
    obtain ⟨k, p⟩ := h z
    obtain ⟨j, _, e⟩ := w.2 _ _ p
    simp only [f, e, reduceCtorEq, ↓reduceIte]

end AlgorithmAnalysis.Bucket

namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ}

/-- The transitive closure table attains its removal bound precisely on
an edgeless graph or a strongly connected graph. -/
theorem closure_work_eq_iff (a : Row n) :
    let G : Net n := ⟨a, fun _ => []⟩
    allPops G = n * (1 + arcs G) ↔ (∀ x, a x = []) ∨ (∀ i x, Path a i x) := by
  intro G
  rw [allPops_eq_iff]
  have row (i x : Fin n) : (∃ k, Walk G [i] x k) ↔ Path a i x := by
    rw [← reach_iff, reach, Option.isSome_iff_exists]
    have w := verified G [i]
    constructor
    · rintro ⟨k, p⟩
      obtain ⟨j, _, e⟩ := w.2 _ _ p
      exact ⟨j, e⟩
    · rintro ⟨k, e⟩
      exact ⟨k, w.1 x k e⟩
  simp only [row, degree, G, List.length_nil, Nat.add_zero, ne_eq, List.length_eq_zero_iff]
  constructor
  · intro h
    by_cases z : ∀ x, a x = []
    · exact .inl z
    push Not at z
    obtain ⟨x, nz⟩ := z
    refine .inr (fun i y => ?_)
    by_cases e : a y = []
    · have p := h y x nz
      have only : ∀ v, Path a y v → v = y := by
        intro v q
        induction q with
        | root => rfl
        | step _ edge ih => simp [ih, e] at edge
      exact (nz ((only x p) ▸ e)).elim
    · exact h i y e
  · rintro (z | s) i x e
    · exact (e (z x)).elim
    · exact s i x

end AlgorithmAnalysis.Search
