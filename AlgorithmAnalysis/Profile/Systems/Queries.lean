module
public import AlgorithmAnalysis.Profile.Systems.Local
public import AlgorithmAnalysis.Core.Joint
public import Mathlib.Tactic.DeriveFintype

/-!
# Classifying successful runs for every initial state

Two successive frontiers detect growth. A backward pass propagates the
affected flags. The answer for a state is either an exact frontier, possibly
empty, or a report of unbounded cost. A projection can flag a particular
counter without rejecting a finite value because of growth in another one.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile.Network
open AlgorithmAnalysis.Profile.System Finset

variable {I : Type} {n : ℕ} (N : Network n I) (flag : Fin n → Bool)

inductive Scan | edge

def spreadStep (v : Fin n → Bool) (s : Fin n) :=
  Measured.count Scan (fun r e => r || v e.2) (flag s) (N.row s)

def spread (k : ℕ) := Measured.layers flag (fun _ => N.spreadStep flag) k

theorem spread_cost (k : ℕ) : (N.spread flag k).cost = k * N.arcs := by
  simp [spread,Measured.layers_cost,spreadStep,Measured.count_exact,arcs]

theorem spread_next (k : ℕ) (s : Fin n) :
    (N.spread flag (k+1)).value s = true ↔ flag s = true ∨
      ∃ a t, N.system.edge s a t ∧ (N.spread flag k).value t = true := by
  have aux (v : Fin n → Bool) (l : List ((I → ℕ) × Fin n)) (b : Bool) :
      l.foldl (fun r e => r || v e.2) b = true ↔
      b = true ∨ ∃ a t, (a,t) ∈ l ∧ v t = true := by
    induction l generalizing b with
    | nil => simp
    | cons e l ih =>
      obtain ⟨a,t⟩ := e
      simp only [List.foldl_cons,ih,Bool.or_eq_true,List.mem_cons,Prod.mk.injEq]
      constructor
      · rintro ((h|h)|⟨c,u,m,h⟩)
        · exact .inl h
        · exact .inr ⟨_,_,.inl ⟨rfl,rfl⟩,h⟩
        · exact .inr ⟨_,_,.inr m,h⟩
      · rintro (h|⟨c,u,(⟨rfl,rfl⟩|m),h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨_,_,m,h⟩
  simp only [spread,Measured.layer_succ,spreadStep,Measured.count_exact]
  exact aux _ _ _

theorem spread_sound (k : ℕ) (s : Fin n) (marked : (N.spread flag k).value s = true) :
    ∃ t, N.system.Reaches s t ∧ flag t = true := by
  induction k generalizing s with
  | zero => exact ⟨_,.refl _ _,marked⟩
  | succ k ih =>
    rcases (N.spread_next flag k s).mp marked with h|⟨a,t,e,p⟩
    · exact ⟨_,.refl _ _,h⟩
    obtain ⟨u,q,ok⟩ := ih _ p
    exact ⟨_,(Reaches.edge e).trans q,ok⟩

theorem spread_complete (s : Fin n) {t} (reach : N.system.Reaches s t) (ok : flag t = true) :
    (N.spread flag (n-1)).value s = true := by
  let R : System (Fin n) I := ⟨fun j => flag j = true,N.system.edge⟩
  have compat {x y a} (p : N.system.Segment x a y) : R.Segment x a y := by
    induction p with
    | nil => exact .nil
    | step e _ ih => exact .step e ih
  obtain ⟨_,p⟩ := (compat reach.choose_spec).follow (.stop ok)
  obtain ⟨l,lt,w,q,_⟩ := p.inside.shorten (fun _ => False) (by simp)
  have go {x l v} (u : R.Run x l v) (k : ℕ) (le : l ≤ k) :
      (N.spread flag k).value x = true := by
    induction u generalizing k with
    | @stop x ok =>
      cases k with
      | zero => exact ok
      | succ k => exact (N.spread_next flag k x).mpr (.inl ok)
    | step e _ ih =>
      cases k with
      | zero => omega
      | succ k => exact (N.spread_next flag k _).mpr (.inr ⟨_,_,e,ih k (by omega)⟩)
  exact go q _ (by simp at lt; omega)

theorem spread_iff (s : Fin n) :
    (N.spread flag (n-1)).value s = true ↔ ∃ t, N.system.Reaches s t ∧ flag t = true :=
  ⟨N.spread_sound _ _ _,fun ⟨_,reach,ok⟩ => N.spread_complete _ _ reach ok⟩

inductive Work | candidate | propagation
  deriving DecidableEq, Fintype

variable [Fintype I]

def pair : Measured Candidate (Table (Fin n) I × Table (Fin n) I) :=
  (N.run n).bind fun F => (Measured.tabulate (N.step F)).map fun G => (F,G)

theorem pair_value : N.pair.value = ((N.run n).value,(N.run (n+1)).value) := rfl
theorem pair_cost : N.pair.cost = (N.run (n+1)).cost := rfl

/-- Use `le` to compare new profiles against the preceding profiles.
The graph scans and candidate emissions use separate counters. -/
def inspect (le : Frontier I → Frontier I → Bool) :
    Joint Work (Table (Fin n) I × (Fin n → Bool)) :=
  (Joint.atEvent Work.candidate N.pair).bind fun (F,G) =>
    (Joint.atEvent Work.propagation (N.spread (fun s => !le (G s) (F s)) (n-1))).map
      (fun marks => (F,marks))

theorem inspect_value (le : Frontier I → Frontier I → Bool) (s : Fin n) :
    (N.inspect le).value.1 = (N.run n).value ∧
      ((N.inspect le).value.2 s = true ↔ ∃ t, N.system.Reaches s t ∧
        le ((N.run (n+1)).value t) ((N.run n).value t) = false) := by
  simp [inspect,Joint.atEvent,Joint.bind,Joint.map,pair_value,spread_iff]

theorem inspect_cost (le : Frontier I → Frontier I → Bool) :
    (N.inspect le).cost Work.candidate = (N.run (n+1)).cost ∧
    (N.inspect le).cost Work.propagation = (n-1) * N.arcs := by
  simp [inspect,Joint.atEvent,Joint.bind,Joint.map,pair_cost,spread_cost]

def classify : Joint Work (Fin n → Option (Frontier I)) :=
  (N.inspect (fun G F => decide (G = F))).map fun (F,marked) s =>
    if marked s then none else some (F s)

theorem classify_spec (s : Fin n) :
    match N.classify.value s with
    | none => ∃ i, N.system.Unbounded s i
    | some F => ExactAt N.system s F := by
  let L := fun G F : Frontier I => decide (G = F)
  have eq : N.classify.value s = if (N.inspect L).value.2 s then none
      else some ((N.run n).value s) := by
    rw [← (N.inspect_value L s).1]
    rfl
  rw [eq]
  by_cases h : (N.inspect L).value.2 s = true
  · simp only [ite_eq_left h]
    rw [← not_forall_not,← N.stable_all]
    obtain ⟨t,reach,bad⟩ := (N.inspect_value L s).2.mp h
    exact fun e => by simp [L,e t reach] at bad
  · simp only [ite_eq_right h]
    rw [local_exact,← N.stable_all]
    intro t reach
    by_contra ne
    exact h ((N.inspect_value L s).2.mpr ⟨t,reach,by simp [L,Ne.symm ne]⟩)

theorem classify_cost :
    N.classify.cost Work.candidate = (N.run (n+1)).cost ∧
    N.classify.cost Work.propagation = (n-1) * N.arcs :=
  N.inspect_cost (fun G F => decide (G = F))

inductive Peak | unreachable | finite (m : ℕ) | unbounded
  deriving Repr, DecidableEq

def compareAt (i : I) (G F : Frontier I) := decide (score (· i) G ≤ score (· i) F)

def peak (i : I) : Joint Work (Fin n → Peak) :=
  (N.inspect (compareAt i)).map fun (F,marked) s =>
    if marked s then .unbounded else
      match score (· i) (F s) with
      | 0 => .unreachable
      | m+1 => .finite m

theorem peak_cost (i : I) :
    (N.peak i).cost Work.candidate = (N.run (n+1)).cost ∧
    (N.peak i).cost Work.propagation = (n-1) * N.arcs :=
  N.inspect_cost (compareAt i)

theorem peak_spec (s : Fin n) (i : I) :
    match (N.peak i).value s with
    | .unbounded => N.system.Unbounded s i
    | .unreachable => ¬ ∃ k v, N.system.Run s k v
    | .finite m => (∃ k v, N.system.Run s k v ∧ v i = m) ∧
        ∀ k v, N.system.Run s k v → v i ≤ m := by
  have view := N.inspect_value (compareAt i) s
  simp only [peak,Joint.map,view.1]
  by_cases h : (N.inspect (compareAt i)).value.2 s = true
  · simp only [ite_eq_left h]
    by_contra bound
    obtain ⟨t,r,bad⟩ := view.2.mp h
    exact (of_decide_eq_false bad) ((N.stable_one s i).mpr bound _ r)
  · simp only [ite_eq_right h]
    have stable : N.Stable s (· = i) := by
      rw [N.stable_on]
      rintro j rfl pump
      have ch := mt (N.stable_one s j).mp (not_not.mpr pump.unbounded)
      push Not at ch
      obtain ⟨t,r,bad⟩ := ch
      exact h (view.2.mpr ⟨t,r,decide_eq_false bad.not_ge⟩)
    have upper {k v} (p : N.system.Run s k v) :
        v i + 1 ≤ score (· i) ((N.run n).value s) := by
      obtain ⟨w,hw,le⟩ := stable.upper p (.refl _ _)
      exact (Nat.succ_le_succ (le _ rfl)).trans (le_sup (f := fun x => x i + 1) hw)
    cases he : score (· i) ((N.run n).value s) with
    | zero =>
      rintro ⟨_,_,p⟩
      have := upper p
      omega
    | succ m =>
      constructor
      · have ne : ((N.run n).value s).Nonempty := by
          by_contra e
          rw [not_nonempty_iff_eq_empty.mp e] at he
          simp [score] at he
        obtain ⟨v,hv,eq⟩ := Finset.exists_mem_eq_sup _ ne (fun x => x i + 1)
        obtain ⟨k,_,p⟩ := (N.through n).attained _ _ hv
        exact ⟨k,v,p,Nat.add_right_cancel (eq.symm.trans he)⟩
      · exact fun _ _ p => Nat.le_of_succ_le_succ ((upper p).trans_eq he)

end AlgorithmAnalysis.Profile.Network
