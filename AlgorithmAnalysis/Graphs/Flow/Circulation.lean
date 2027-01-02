module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Circulations with lower and upper bounds

Subtract the lower bounds, and supply each vertex with the excess
inflow it receives from them. The auxiliary network uses skew flows.
The positive part of a skew flow restores directed edge values,
including on antiparallel pairs.
-/
@[expose] public section
namespace AlgorithmAnalysis.Circulation
open Flow Finset Measured
variable {n : ℕ}

def Valid (l u f : Mat n) :=
  (∀ i j, l i j ≤ f i j ∧ f i j ≤ u i j) ∧
  ∀ i, (∑ j, f i j) = ∑ j, f j i

def demand (l : Mat n) (i : Fin n) := (∑ j, l j i) - ∑ j, l i j
def supply (l : Mat n) (i : Fin n) := max (demand l i) 0
def drain (l : Mat n) (i : Fin n) := max (-demand l i) 0
def total (l : Mat n) := ∑ i, supply l i

theorem net (l : Mat n) (i : Fin n) : supply l i - drain l i = demand l i := by
  unfold supply drain
  omega

theorem totals (l : Mat n) : total l = ∑ i, drain l i := by
  have e : ∑ i, demand l i = 0 := by
    unfold demand
    rw [sum_sub_distrib,sum_comm,sub_self]
  simp_rw [← net l] at e
  rw [sum_sub_distrib] at e
  exact sub_eq_zero.mp e

abbrev src (n : ℕ) := (0 : Fin (n+2))
abbrev dst (n : ℕ) := (0 : Fin (n+1)).succ
abbrev embed (i : Fin n) := i.succ.succ

def line (s t : ℤ) (a : Fin n → ℤ) : Fin (n+2) → ℤ := Fin.cases s (Fin.cases t a)

def extend (a b c d : Fin n → ℤ) (w : Mat n) : Mat (n+2) :=
  Fin.cases (line 0 0 a) (Fin.cases (line 0 0 b) (fun i => line (c i) (d i) (w i)))

def capacity (l u : Mat n) :=
  extend (supply l) (fun _ => 0) (fun _ => 0) (drain l) (fun i j => u i j-l i j)

def carry (l f : Mat n) :=
  extend (supply l) (fun i => -drain l i) (fun i => -supply l i) (drain l)
    (fun i j => (f i j-l i j) - (f j i-l j i))

def recover (l : Mat n) (F : Mat (n+2)) : Mat n :=
  fun i j => l i j + max 0 (F (embed i) (embed j))

variable {l u f : Mat n} {F : Mat (n+2)}

theorem all_nodes {P : Fin (n+2) → Prop} (s : P (src n)) (t : P (dst n))
    (v : ∀ i, P (embed i)) : ∀ x, P x := Fin.cases s (Fin.cases t v)

theorem nonnegative (ok : ∀ i j, l i j ≤ u i j) :
    ∀ x y, 0 ≤ capacity l u x y := by
  apply all_nodes
  · apply all_nodes <;> simp only [capacity,extend,line,src,dst,embed,Fin.cases_succ,Fin.cases_zero]
    all_goals simp [supply]
  · apply all_nodes <;> simp only [capacity,extend,line,src,dst,embed,Fin.cases_succ,Fin.cases_zero]
    all_goals simp
  · intro i
    apply all_nodes <;> simp only [capacity,extend,line,src,dst,embed,Fin.cases_succ,Fin.cases_zero]
    all_goals simp [drain,ok]

theorem sum_line (g : Mat (n+2)) (v : Fin (n+2)) :
    Flow.div g v = g v (src n) + (g v (dst n) + ∑ i : Fin n, g v (embed i)) := by
  rw [Flow.div,Fin.sum_univ_succ,Fin.sum_univ_succ]

theorem Valid.carry_spec (h : Valid l u f) :
    Feasible (capacity l u) (src n) (dst n) (carry l f) ∧
      Flow.div (carry l f) (src n) = total l := by
  have bounds (i j : Fin n) := h.1 i j
  have flow (i : Fin n) :
      (∑ j, ((f i j-l i j) - (f j i-l j i))) = demand l i := by
    rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,h.2,demand]
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply all_nodes <;> first | apply all_nodes | (intro i; apply all_nodes)
    all_goals
      simp only [capacity,carry,extend,line,src,dst,embed,Fin.cases_succ,Fin.cases_zero,
        drain,supply]
      try intro j
      first | omega | grind
  · intro x hs ht
    cases x using Fin.cases with
    | zero => exact (hs rfl).elim
    | succ x =>
      cases x using Fin.cases with
      | zero => exact (ht rfl).elim
      | succ i =>
        rw [sum_line]
        simp only [carry,extend,line,src,dst,embed,Fin.cases_zero,Fin.cases_succ,flow]
        have := net l i
        omega
  · rw [sum_line]
    simp only [carry,extend,line,src,dst,embed,total,Fin.cases_zero,Fin.cases_succ]; simp

def fed (F : Mat (n+2)) (i : Fin n) := F (src n) (embed i)
def used (F : Mat (n+2)) (i : Fin n) := F (embed i) (dst n)

theorem through (h : Feasible (capacity l u) (src n) (dst n) F) (i : Fin n) :
    ∑ j : Fin n, F (embed i) (embed j) = fed F i - used F i := by
  have p := h.2 (embed i) (Fin.succ_ne_zero _) (by
    intro e
    have := congrArg Fin.val e
    simp only [embed,dst,Fin.val_succ,Fin.val_zero] at this
    omega)
  rw [sum_line,(h.1 _ (src n)).1] at p
  unfold fed used
  omega

theorem terminal_flow (h : Feasible (capacity l u) (src n) (dst n) F) :
    Flow.div F (src n) = ∑ i, fed F i ∧ (∑ i, fed F i) = ∑ i, used F i := by
  have b := h.1 (src n) (src n)
  have c := h.1 (src n) (dst n)
  have d := h.1 (dst n) (src n)
  change _ ∧ _ ≤ 0 at c d
  have z : (∑ i : Fin n, ∑ j : Fin n, F (embed i) (embed j)) = 0 := by
    have e : (∑ i : Fin n, ∑ j : Fin n, F (embed i) (embed j)) =
        -(∑ i : Fin n, ∑ j : Fin n, F (embed i) (embed j)) := by
      conv => lhs; rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => (h.1 _ _).1
    omega
  rw [sum_line]
  simp_rw [through h] at z
  rw [sum_sub_distrib] at z
  exact ⟨by unfold fed; omega,sub_eq_zero.mp z⟩

theorem flow_limit (h : Feasible (capacity l u) (src n) (dst n) F) :
    Flow.div F (src n) ≤ total l := by
  rw [(terminal_flow h).1]
  exact sum_le_sum (fun i _ => (h.1 _ _).2)

theorem recover_spec (h : Feasible (capacity l u) (src n) (dst n) F)
    (eq : Flow.div F (src n) = total l) (ok : ∀ i j, l i j ≤ u i j) :
    Valid l u (recover l F) := by
  obtain ⟨a,b⟩ := terminal_flow h
  have s : ∀ i ∈ univ, fed F i = supply l i :=
    (sum_eq_sum_iff_of_le (fun i _ => (show fed F i ≤ supply l i from (h.1 _ _).2))).mp
      (a.symm.trans eq)
  have t : ∀ i ∈ univ, used F i = drain l i :=
    (sum_eq_sum_iff_of_le (fun i _ => (show used F i ≤ drain l i from (h.1 _ _).2))).mp
      (b.symm.trans (a.symm.trans (eq.trans (totals l))))
  constructor
  · intro i j
    have cap : F (embed i) (embed j) ≤ u i j-l i j := (h.1 _ _).2
    have := ok i j
    unfold recover
    omega
  · intro i
    have r := through h i
    rw [s i (mem_univ _),t i (mem_univ _),net,demand] at r
    have e (j : Fin n) : recover l F i j - recover l F j i =
        F (embed i) (embed j) + (l i j-l j i) := by
      have := (h.1 (embed i) (embed j)).1
      unfold recover
      omega
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,r]
    omega

inductive Augment | path

def solve (l u : Mat n) : Measured Augment (Option (Mat n)) :=
  if ∀ i j, l i j ≤ u i j then
    let z := shortestFlow (capacity l u) (src n) (dst n)
    ⟨if Flow.div z.1.f (src n) = total l then some (recover l z.1.f) else none,z.2⟩
  else .pure none

def Result (l u : Mat n) : Option (Mat n) → Prop
  | none => ∀ f, ¬Valid l u f
  | some f => Valid l u f

theorem solve_spec (l u : Mat n) :
    (solve l u).Ensures (min (total l).toNat (limit (capacity l u) (src n) (dst n)))
      (Result l u) := by
  rw [solve]
  split
  next ok =>
    obtain ⟨r,b⟩ := edmonds_karp (nonnegative ok)
      (show src n ≠ dst n from Ne.symm (Fin.succ_ne_zero _))
    refine ⟨?_,?_⟩
    · obtain ⟨p,q⟩ := le_min_iff.mp b
      rw [← r.2.2.1] at q
      exact le_min (q.trans (Int.toNat_le_toNat (flow_limit r.1)))
        (p.trans (budget_le _ _ _))
    · dsimp only
      split
      next eq => exact recover_spec r.1 eq ok
      next no =>
        intro f v
        obtain ⟨h,e⟩ := v.carry_spec
        exact no (le_antisymm (flow_limit r.1) (e.symm.trans_le (r.2.2.2.1 _ h)))
  next bad => exact ⟨Nat.zero_le _,fun f h => bad (fun i j => (h.1 i j).1.trans (h.1 i j).2)⟩

theorem exists_iff (l u : Mat n) : (solve l u).value ≠ none ↔ ∃ f, Valid l u f := by
  have h := (solve_spec l u).2
  cases e : (solve l u).value with
  | none => rw [e] at h; exact iff_of_false (fun q => q rfl) (fun ⟨_,p⟩ => h _ p)
  | some f => rw [e] at h; exact iff_of_true (by simp) ⟨_,h⟩

end AlgorithmAnalysis.Circulation
