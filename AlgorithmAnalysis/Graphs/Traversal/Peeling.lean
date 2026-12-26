module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket

@[expose] public section

/-! # Core decomposition and degeneracy

Repeatedly discard vertices with fewer than the required number of
remaining neighbors. Count distinct outgoing neighbors and ignore loops.
For symmetric adjacency lists this computes the usual undirected core. -/

namespace AlgorithmAnalysis.Search

open Bucket Finset

variable {n : ℕ} {a : Row n} {s t : Finset (Fin n)} {v : Fin n} {k j : ℕ}

/-- Distinct out-neighbors of a vertex within the selected subgraph. -/
def neighbors (a : Row n) (s : Finset (Fin n)) (v : Fin n) :=
  s.filter fun u => u ≠ v ∧ u ∈ a v

/-- Every vertex in the induced subgraph has at least the requested degree. -/
def MinDegree (a : Row n) (k : ℕ) (s : Finset (Fin n)) :=
  ∀ v ∈ s, k ≤ (neighbors a s v).card

namespace Core

def prune (a : Row n) (k : ℕ) (s : Finset (Fin n)) :=
  s.filter fun v => k ≤ (neighbors a s v).card

/-- Simultaneous deletion rounds, stopping at the first fixed point. -/
def peel (a : Row n) (k : ℕ) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, s => s
  | i + 1, s =>
    let t := prune a k s
    if t = s then s else peel a k i t

theorem survives (h : MinDegree a k t) (sub : t ⊆ s) : t ⊆ prune a k s := by
  intro v hv
  have mono : neighbors a t v ⊆ neighbors a s v := filter_subset_filter _ sub
  exact mem_filter.mpr ⟨sub hv, (h v hv).trans (card_le_card mono)⟩

theorem peel_spec (a : Row n) (k : ℕ) {i : ℕ} (fuel : s.card ≤ i) :
    MinDegree a k (peel a k i s) ∧
    ∀ t ⊆ s, MinDegree a k t → t ⊆ peel a k i s := by
  induction i generalizing s with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨by simp [peel, hs, MinDegree], fun _ sub _ => sub⟩
  | succ i ih =>
    simp only [peel]
    split
    next eq => exact ⟨filter_eq_self.mp eq, fun _ sub _ => sub⟩
    next ne =>
      have sub : prune a k s ⊆ s := filter_subset _ _
      have drop : (prune a k s).card < s.card :=
        lt_of_not_ge fun le => ne (eq_of_subset_of_card_le sub le)
      obtain ⟨h, largest⟩ := ih (s := prune a k s) (by omega)
      exact ⟨h, fun t sub ok => largest t (survives ok sub) ok⟩

end Core

/-- The greatest induced subgraph of minimum outdegree at least `k`. -/
def kCore (a : Row n) (k : ℕ) := Core.peel a k n univ

theorem kCore_spec (a : Row n) (k : ℕ) :
    MinDegree a k (kCore a k) ∧ ∀ s, MinDegree a k s → s ⊆ kCore a k := by
  obtain ⟨ok, max⟩ := Core.peel_spec a k (s := univ) (i := n) (by simp)
  exact ⟨ok, fun s h => max s (subset_univ _) h⟩

theorem kCore_iff :
    v ∈ kCore a k ↔ ∃ s, v ∈ s ∧ MinDegree a k s :=
  ⟨fun h => ⟨_, h, (kCore_spec a k).1⟩, fun ⟨s, mem, ok⟩ => (kCore_spec a k).2 s ok mem⟩

theorem kCore_antitone (a : Row n) (le : j ≤ k) : kCore a k ⊆ kCore a j :=
  (kCore_spec a j).2 _ fun x h => le.trans ((kCore_spec a k).1 x h)

/-- Compute the core layers once and read each vertex's largest threshold. -/
@[macro_inline] def coreNumber (a : Row n) : Fin n → ℕ :=
  let layers := Vector.ofFn fun i : Fin (n + 1) => kCore a i.val
  fun v => univ.sup fun i : Fin (n + 1) => if v ∈ layers[i] then i.val else 0

theorem coreNumber_iff : k ≤ coreNumber a v ↔ v ∈ kCore a k := by
  cases k with
  | zero =>
    exact ⟨fun _ => (kCore_spec a 0).2 univ (fun _ _ => Nat.zero_le _) (mem_univ v),
      fun _ => Nat.zero_le _⟩
  | succ k =>
    unfold coreNumber
    rw [Finset.le_sup_iff (Nat.succ_pos k)]
    constructor
    · rintro ⟨i, _, le⟩
      split at le
      next h => exact kCore_antitone a le (by simpa using h)
      next => omega
    · intro h
      have bound := ((kCore_spec a (k+1)).1 v h).trans (card_le_univ _)
      rw [Fintype.card_fin] at bound
      refine ⟨⟨k+1, by omega⟩, mem_univ _, ?_⟩
      simp [h]

/-- The maximum core number, with value zero for no vertices. -/
def degeneracy (a : Row n) := univ.sup (coreNumber a)

/-- The degree bound available in every nonempty induced subgraph is
exactly the degeneracy. -/
theorem degeneracy_le_iff :
    degeneracy a ≤ k ↔ ∀ s : Finset (Fin n), s.Nonempty →
      ∃ v ∈ s, (neighbors a s v).card ≤ k := by
  rw [degeneracy, Finset.sup_le_iff]
  constructor
  · intro h s hs
    by_contra! high
    obtain ⟨v, hv⟩ := hs
    have mem : v ∈ kCore a (k+1) := kCore_iff.mpr ⟨s, hv, high⟩
    exact (Nat.not_succ_le_self k) ((coreNumber_iff.mpr mem).trans (h v (mem_univ v)))
  · intro h v _
    by_contra! gt
    have mem : v ∈ kCore a (k+1) := coreNumber_iff.mp gt
    obtain ⟨x, hx, le⟩ := h _ ⟨v, mem⟩
    exact (Nat.not_succ_le_self k) (((kCore_spec a (k+1)).1 x hx).trans le)

end AlgorithmAnalysis.Search
