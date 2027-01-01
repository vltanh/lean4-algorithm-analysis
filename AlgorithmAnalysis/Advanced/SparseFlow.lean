module
public import AlgorithmAnalysis.Advanced.Augment
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Indexed Edmonds–Karp. Rows list both directions of the nonzero
capacity support in increasing index order. Access to capacities, flow,
labels, and reverse slots is constant time. The dense definitions below
specify the initial input rows and are not run at each search. -/
@[expose] public section
namespace AlgorithmAnalysis.SparseFlow
open Flow Bucket
variable {n : ℕ} {s t x y : Fin n} {c f : Mat n}

def row (c : Mat n) (x : Fin n) :=
  (List.finRange n).filter fun y => decide ((x,y) ∈ support c)

def live (c f : Mat n) (x : Fin n) :=
  (row c x).filter fun y => decide (f x y < c x y)

def parent (c f : Mat n) (d : Dist n) (x : Fin n) (k : ℕ) :=
  ((row c x).find? fun y => decide (d y = k ∧ f y x < c y x)).getD x

theorem supported (diag : ∀ i, c i i = 0) (ok : Feasible c s t f) (r : f x y < c x y) :
    (x,y) ∈ support c ∧ (y,x) ∈ support c := by
  obtain ⟨a,_⟩ := ok.1 x y
  have b := (ok.1 y x).2
  have ne : x ≠ y := by
    rintro rfl
    have := diag x
    omega
  simp [support,ne,ne.symm]
  omega

theorem live_eq (diag : ∀ i, c i i = 0) (ok : Feasible c s t f) :
    live c f = residual c f := by
  funext i
  unfold live row residual
  rw [List.filter_filter]
  apply congrArg (fun p => List.filter p (List.finRange n))
  funext j
  by_cases h : f i j < c i j
  · simp [h,(supported diag ok h).1]
  · simp [h]

theorem parent_eq (diag : ∀ i, c i i = 0) (ok : Feasible c s t f) :
    parent c f = predV c f := by
  funext d i k
  unfold parent row predV
  rw [List.find?_filter]
  apply congrArg (fun p => ((List.finRange n).find? p).getD i)
  funext j
  by_cases h : f j i < c j i
  · simp [h,(supported diag ok h).2]
  · simp [h]

theorem entries (c : Mat n) : ∑ i, (row c i).length = (support c).card := by
  have one : ∀ i, (row c i).length =
      (Finset.univ.filter fun j => (i,j) ∈ support c).card := by
    intro i
    unfold row
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext j
    simp
  simp_rw [one,Finset.card_filter]
  rw [← Fintype.sum_prod_type (fun p => if p ∈ support c then 1 else 0)]
  simp

theorem arcs_le (diag : ∀ i, c i i = 0) (ok : Feasible c s t f) :
    arcs (Flow.net c f) ≤ (support c).card := by
  rw [arcs, ← List.sum_toFinset _ (List.nodup_finRange n)]
  have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [h,← entries]
  apply Finset.sum_le_sum
  intro i _
  simp only [degree,Flow.net,List.length_nil,zero_add,← live_eq diag ok]
  exact List.length_filter_le _ _


/-- Each pass reserves three vertex sweeps (labels, materializing distances
and the singleton cut/divergence or output side) and two scans of the
oriented support (live arcs and indexing predecessors). The queue events,
visited adjacency entries, and three path passes (backtrace, minimum, push)
depend on the actual search. Unused prepaid scans may be omitted. -/
def pass (c f : Mat n) (s t : Fin n) :=
  let z := Bounds.traverse (Flow.net c f) [s]
  3*n + 2*(∑ i, (row c i).length) + z.cost + visited (Flow.net c f) z.value +
    3*(Augment.selected c f s t).length

theorem pass_le (diag : ∀ i, c i i = 0) (ok : Feasible c s t f) :
    pass c f s t ≤ 6*n + 5*(support c).card + 1 := by
  have h := Bounds.traverse_reached (Flow.net c f) [s]
  have a := arcs_le diag ok
  have b := level_le c f s t
  have l : (Augment.selected c f s t).length = dist c f s t := by
    suffices ∀ k i, (Augment.back c f s k i).length = k from this _ _
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; simp [Augment.back, ih]
  unfold pass
  rw [entries,l]
  simp only [List.length_cons,List.length_nil] at h
  dsimp only
  omega

def meter (c : Mat n) (s t : Fin n) : ℕ → Mat n → ℕ
  | 0,f => pass c f s t
  | b+1,f => pass c f s t + if dist c f s t < n then meter c s t b (advance c f s t) else 0

theorem meter_le (diag : ∀ i, c i i = 0) (st : s ≠ t) (ok : Feasible c s t f) (b : ℕ) :
    meter c s t b f ≤ ((search c s t b f).2+1)*(6*n+5*(support c).card+1) := by
  induction b generalizing f with
  | zero => simpa [meter,search] using pass_le diag ok
  | succ b ih =>
    rw [meter,search]
    split
    next h =>
      have k := ih (step ok st h).1
      dsimp only
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (pass_le diag ok) k).trans_eq (Nat.add_comm _ _)
    next => simpa using pass_le diag ok

/-- Include the extra BFS and edge sweep to initialize the potential. -/
def work (c : Mat n) (s t : Fin n) :=
  let f : Mat n := fun _ _ => 0
  pass c f s t + (support c).card + meter c s t (budget c s t) f

theorem adaptive (nonneg : ∀ i j, 0 ≤ c i j) (diag : ∀ i, c i i = 0) (st : s ≠ t) :
    let r := shortestFlow c s t
    Optimal c s t r.1 ∧ work c s t ≤
      (min (budget c s t) (cut c r.1.side).toNat + 2)*(6*n+5*(support c).card+1)
        + (support c).card := by
  obtain ⟨o,k⟩ := edmonds_karp nonneg st
  refine ⟨o,?_⟩
  have ok : Feasible c s t (fun _ _ => 0) := by simp [Feasible,div,nonneg]
  have a := meter_le diag st ok (budget c s t)
  have h := Nat.mul_le_mul_right (6*n+5*(support c).card+1) (Nat.succ_le_succ k)
  have p := pass_le diag ok
  dsimp only [work,shortestFlow] at *
  rw [Nat.succ_mul]
  simp only [Nat.succ_eq_add_one] at h
  omega

theorem active_bound (nonneg : ∀ i j, 0 ≤ c i j) (diag : ∀ i, c i i = 0)
    (st : s ≠ t) (compact : n ≤ 2*(support c).card) :
    work c s t ≤ 55*n*(support c).card^2 := by
  let E := (support c).card
  have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have pe : 0 < E := by unfold E; omega
  have le : E ≤ n*E := by simpa using Nat.mul_le_mul_right E pos
  have b : budget c s t ≤ n*E := by
    apply (budget_le c s t).trans
    rw [limit, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) (Finset.card_le_card (Finset.filter_subset _ _))
  have w := (adaptive nonneg diag st).2
  refine w.trans ?_
  have m : min (budget c s t) (cut c (shortestFlow c s t).1.side).toNat + 2 ≤ 3*(n*E) := by omega
  have v : 6*n + 5*(support c).card + 1 ≤ 18*E := by unfold E at *; omega
  have e : E ≤ n*E*E := le.trans (by simpa using Nat.mul_le_mul_left (n*E) pe)
  exact (Nat.add_le_add (Nat.mul_le_mul m v) e).trans_eq (by unfold E; ring)

end AlgorithmAnalysis.SparseFlow
