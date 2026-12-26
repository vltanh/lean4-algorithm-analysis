module
public import AlgorithmAnalysis.Graphs.Applications.Applications
public import AlgorithmAnalysis.Graphs.Traversal.Accounting

@[expose] public section

/-! Ranking the condensation without assuming any SCC implementation correct.
The tie breaker is the first occurrence of an identical predecessor set.
It separates even incomparable components with the same predecessor count. -/
namespace AlgorithmAnalysis.Search
open Bucket
variable {n : ℕ} {a : Row n} {x y z : Fin n}

theorem Path.append (u : Path a x y) (v : Path a y z) : Path a x z := by
  induction v with
  | root => exact u
  | step _ e ih => exact .step ih e

/-- Materialize one DFS row per source. Keep each table outside its lookup
lambda so partially applied functions do not rebuild it at each access. -/
def traversals (a : Row n) := Vector.ofFn fun i => (dfs a [i]).1
@[macro_inline] def closure (a : Row n) :=
  let t := traversals a
  fun i j : Fin n => ((t[i]'i.isLt)[j]'j.isLt).isSome
theorem closure_iff : closure a x y ↔ Path a x y := by
  simpa [closure,traversals,reach] using reach_iff a x y

/-- Exact work over the rows of reflexive transitive closure. For each
source the stack has no level changes or reversals. -/
theorem closure_work (a : Row n) :
    let G : Net n := ⟨a,fun _ => []⟩
    let t := traversals a
    ∃ p e q : Fin n → ℕ,
      (∀ i, Ledger G 0 (Vector.replicate n none) [i] [] t[i] (p i) (e i) 0 0 (q i) ∧
        e i = visited G t[i] ∧ q i ≤ p i) ∧
      (∑ i, p i) = n + ∑ i, e i ∧ (∑ i, p i) ≤ n * (1 + arcs G) := by
  intro G t
  have row (i : Fin n) : ∃ p e q, Ledger G 0 (Vector.replicate n none) [i] [] t[i] p e 0 0 q ∧
      e = visited G t[i] ∧ q ≤ p ∧ p = 1 + e ∧ e ≤ arcs G := by
    obtain ⟨p,e,v,j,q,w,r,b,u,_,l,h,_⟩ := work G [i]
    have noRev := (audit w).2.2.1
    simp [ones,G] at noRev
    have fv : v = 0 := by omega
    have fj : j = 0 := by omega
    subst v j
    have eq : t[i] = (run G [i]).1 := by simp [t,traversals,G,dfs]
    rw [eq]
    exact ⟨p,e,q,w,b,h,r,u⟩
  choose p e q u using row
  refine ⟨p,e,q,fun i => ⟨(u i).1,(u i).2.1,(u i).2.2.1⟩,?_,?_⟩
  · simp_rw [fun i => (u i).2.2.2.1]
    simp [Finset.sum_add_distrib]
  · calc
      _ ≤ ∑ _ : Fin n, (1 + arcs G) := Finset.sum_le_sum fun i _ =>
        (u i).2.2.2.1.le.trans (Nat.add_le_add_left (u i).2.2.2.2 1)
      _ = _ := by simp

@[macro_inline] def past (a : Row n) :=
  let r := closure a
  cache fun y => Finset.univ.filter fun i => r i y

theorem past_iff : x ∈ past a y ↔ Path a x y := by simp [past,cache_at,closure_iff]

@[macro_inline] def number (a : Row n) :=
  let p := past a
  let l := List.ofFn p
  cache fun x => (n+1)*(p x).card + l.idxOf (p x)

theorem number_lt (h : (past a x).card < (past a y).card) :
    number a x < number a y := by
  have r := Nat.mul_le_mul_left (n+1) h
  rw [Nat.mul_succ] at r
  have l := List.idxOf_le_length (a := past a x) (l := List.ofFn (past a))
  rw [List.length_ofFn] at l
  simp only [number,cache_at]
  omega

theorem number_mono (h : Path a x y) : number a x ≤ number a y := by
  have sub : past a x ⊆ past a y := fun _ e => past_iff.mpr ((past_iff.mp e).append h)
  rcases lt_or_ge (past a x).card (past a y).card with t|t
  · exact (number_lt t).le
  · simp only [number,cache_at,Finset.eq_of_subset_of_card_le sub t,le_refl]

theorem number_iff : number a x = number a y ↔ Path a x y ∧ Path a y x := by
  constructor
  · intro e
    have v : (past a x).card = (past a y).card := by
      rcases lt_trichotomy (past a x).card (past a y).card with h|h|h
      · exact ((number_lt h).ne e).elim
      · exact h
      · exact ((number_lt h).ne e.symm).elim
    simp only [number,cache_at,v,Nat.add_right_inj] at e
    have m : past a x ∈ List.ofFn (past a) := List.mem_ofFn.mpr ⟨_,rfl⟩
    have t := (List.idxOf_inj m).mp e
    constructor
    · apply past_iff.mp; rw [← t]; exact past_iff.mpr .root
    · apply past_iff.mp; rw [t]; exact past_iff.mpr .root
  · exact fun h => le_antisymm (number_mono h.1) (number_mono h.2)

def sorted (a : Row n) :=
  let k := number a
  (List.finRange n).mergeSort fun i j => decide (k i ≤ k j)

theorem sorted_iff (a : Row n) : Topo a (sorted a) ↔ ¬ cycle a := by
  refine ⟨Topo.acyclic,fun ac => ⟨List.mergeSort_perm _ _,?_⟩⟩
  intro i j edge
  have f : Path a i j := .step .root edge
  have lt := lt_of_le_of_ne (number_mono f) (fun e =>
    ac ((cycle_iff a).mpr ⟨_,_,edge,(number_iff.mp e).2⟩))
  have pw : (sorted a).Pairwise (fun x y => decide (number a x ≤ number a y) = true) :=
    List.pairwise_mergeSort (by simp; intros; omega) (by simp; intros; omega) _
  have perm : (sorted a).Perm (List.finRange n) := List.mergeSort_perm _ _
  have pos (x : Fin n) := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_finRange x))
  apply lt_of_not_ge
  intro g
  rcases g.eq_or_lt with h|h
  · have t := (List.idxOf_inj (perm.mem_iff.mpr (List.mem_finRange j))).mp h
    exact lt.ne (congrArg _ t.symm)
  · have t := List.pairwise_iff_getElem.mp pw _ _ (pos j) (pos i) h
    rw [List.getElem_idxOf,List.getElem_idxOf,decide_eq_true_eq] at t
    exact lt.not_ge t

def paired (a : Row n) (inv : Fin n → Fin n) :=
  (∀ i, inv (inv i) = i) ∧ (∀ i, ∀ j ∈ a i, inv i ∈ a (inv j))
instance (a : Row n) (inv : Fin n → Fin n) : Decidable (paired a inv) := by
  unfold paired; infer_instance

@[macro_inline] def valuation (a : Row n) (inv : Fin n → Fin n) :=
  let k := number a
  cache fun i => decide (k (inv i) < k i)

theorem valuation_model {inv} (dual : paired a inv) (ok : ∀ i, ¬ strong a i (inv i)) :
    Model a inv (valuation a inv) := by
  constructor
  · intro i
    have ne : number a i ≠ number a (inv i) :=
      fun e => ok _ ((strong_iff _ _ _).mpr (number_iff.mp e))
    apply Bool.eq_iff_iff.mpr
    simp [valuation,cache_at,dual.1]
    omega
  · intro i j e
    have t := number_mono (a := a) (x := i) (.step .root e)
    have u := number_mono (a := a) (x := inv j) (.step .root (dual.2 i j e))
    simp only [valuation,cache_at,decide_eq_true_eq]
    omega


theorem model_iff {inv} (dual : paired a inv) :
    (∃ p, Model a inv p) ↔ ∀ i, ¬ strong a i (inv i) :=
  ⟨fun m _ e => conflict e m,fun ok => ⟨_,valuation_model dual ok⟩⟩

def lo (x : Fin n) : Fin (n+n) := ⟨x.val,by omega⟩
def hi (x : Fin n) : Fin (n+n) := ⟨n+x.val,by omega⟩

theorem flip_edge (e : y ∈ a x ∨ x ∈ a y) :
    number (liftParity a) (lo x) = number (liftParity a) (hi y) := by
  apply number_iff.mpr
  constructor
  · apply Path.step Path.root
    simp only [liftParity,cache_at,lo,dite_eq_left x.isLt]
    exact List.mem_map.mpr ⟨y,by simpa using e,rfl⟩
  · apply Path.step Path.root
    simp only [liftParity,cache_at,hi,dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n y.val))]
    exact List.mem_map.mpr ⟨x,by simpa using e.symm,rfl⟩

@[macro_inline] def paint (a : Row n) :=
  let k := number (liftParity a)
  cache fun i => decide (k (lo i) < k (hi i))

theorem paint_proper (ok : ∀ i, ¬ doubled a i) : Proper a (paint a) := by
  intro i j e
  have ne : number (liftParity a) (lo i) ≠ number (liftParity a) (hi i) :=
    fun u => ok i (reach_iff _ _ _ |>.mpr (number_iff.mp u).1)
  have l := flip_edge (a := a) (x := i) (y := j) (Or.inl e)
  have r := flip_edge (a := a) (x := j) (y := i) (Or.inr e)
  simp only [paint,cache_at]
  intro he
  have iff := Bool.eq_iff_iff.mp he
  simp only [decide_eq_true_eq] at iff
  omega

theorem proper_iff : (∃ p, Proper a p) ↔ ∀ i, ¬ doubled a i :=
  ⟨fun m _ e => odd e m,fun ok => ⟨_,paint_proper ok⟩⟩
end AlgorithmAnalysis.Search
