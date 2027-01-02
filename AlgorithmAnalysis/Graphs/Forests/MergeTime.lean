module
public import AlgorithmAnalysis.Graphs.Forests.Reconstruction

/-!
# First connection in an edge stream

Climb the auxiliary forest from both endpoints. Of the two outgoing
links, the earlier one must be active at every threshold at which the
vertices are connected. The union sizes bound the number of steps.
-/
@[expose] public section
namespace AlgorithmAnalysis.Disjoint.Reconstruction
open Measured
variable {V : Type} {es : List (V × V)} {s : Index V}

def byTime (k : ℕ) (q : Option ℕ) := ∃ d, q = some d ∧ d ≤ k

theorem byTime_max (k d : ℕ) (q : Option ℕ) :
    byTime k (q.map (max d)) ↔ d ≤ k ∧ byTime k q := by
  cases q <;> simp [byTime]

variable [Fintype V] [DecidableEq V] {f : V → V}

theorem History.earlier (a : History es s f) (x y : V) (ne : x ≠ y)
    (first : s.table.parent y = y ∨ s.day x ≤ s.day y) (k : ℕ) :
    Connected (es.take k) x y ↔ s.day x ≤ k ∧ Connected (es.take k) (s.table.parent x) y := by
  constructor
  · intro h
    have le : s.day x ≤ k := by
      by_contra gt
      have u : barrier s k x := .inr (by omega)
      have v : barrier s k y := first.imp_right (by omega)
      exact ne (a.separate _ _ _ u v h)
    exact ⟨le,.trans _ _ _ (.symm _ _ (a.paths _ _ le)) h⟩
  · rintro ⟨le,h⟩
    exact .trans _ _ _ (a.paths _ _ le) h

def rank (s : Index V) (x : V) := Nat.log 2 (Fintype.card V) - Nat.log 2 (s.table.size x)

theorem History.climb (a : History es s f) (x : V) (h : s.table.parent x ≠ x) :
    rank s (s.table.parent x) < rank s x := by
  have m := Nat.log_mono_right (b := 2) (a.dsu.growth x h)
  rw [Nat.mul_comm,Nat.log_mul_base (by decide : 1 < 2) (a.dsu.positive x).ne'] at m
  have b := Nat.log_mono_right (b := 2) (a.dsu.bounded (s.table.parent x))
  unfold rank
  omega

def walk (s : Index V) : ℕ → V → V → Measured Read (Option ℕ)
  | 0,_,_ => .pure none
  | j+1,x,y => if x=y then .pure (some 0) else
    (Measured.mk (s.table.parent x) 1).bind fun a =>
    (Measured.mk (s.table.parent y) 1).bind fun b =>
      if a=x ∧ b=y then .pure none
      else if a ≠ x ∧ (b=y ∨ s.day x ≤ s.day y)
        then (walk s j a y).map (Option.map (max (s.day x)))
        else (walk s j b x).map (Option.map (max (s.day y)))

theorem History.walk_spec (a : History es s f) (j : ℕ) (x y : V)
    (cap : rank s x + rank s y < j) :
    (walk s j x y).Ensures (2*j) fun q =>
      ∀ k, byTime k q ↔ Connected (es.take k) x y := by
  induction j generalizing x y with
  | zero => omega
  | succ j ih =>
    rw [walk]
    split
    next h =>
      subst y
      exact ⟨Nat.zero_le _,fun k => iff_of_true ⟨0,rfl,Nat.zero_le _⟩ (.refl _)⟩
    next ne =>
      simp only [Measured.bind,Ensures]
      by_cases h : s.table.parent x = x ∧ s.table.parent y = y
      · rw [ite_eq_left h]
        refine ⟨by simp [Measured.pure]; omega,fun k => ?_⟩
        exact iff_of_false (by simp [byTime,Measured.pure]) (fun e =>
          ne (a.separate _ _ _ (.inl h.1) (.inl h.2) e))
      · rw [ite_eq_right h]
        by_cases u : s.table.parent x ≠ x ∧
            (s.table.parent y = y ∨ s.day x ≤ s.day y)
        · rw [ite_eq_left u]
          obtain ⟨c,h⟩ := ih (s.table.parent x) y (by have := a.climb x u.1; omega)
          simp only [Measured.map]
          refine ⟨by omega,fun k => ?_⟩
          rw [byTime_max,h,a.earlier x y ne u.2]
        · rw [ite_eq_right u]
          have e : s.table.parent y ≠ y := by grind
          have first : s.table.parent x = x ∨ s.day y ≤ s.day x := by grind
          obtain ⟨c,h⟩ := ih (s.table.parent y) x (by have := a.climb y e; omega)
          simp only [Measured.map]
          refine ⟨by omega,fun k => ?_⟩
          rw [byTime_max,h,← a.earlier y x (Ne.symm ne) first]
          exact ⟨fun q => .symm _ _ q,fun q => .symm _ _ q⟩

def query (s : Index V) (x y : V) := walk s (2 * Nat.log 2 (Fintype.card V) + 1) x y

theorem History.query_spec (a : History es s f) (x y : V) :
    (query s x y).Ensures (4 * Nat.log 2 (Fintype.card V) + 2)
      fun q => ∀ k, byTime k q ↔ Connected (es.take k) x y := by
  have h := a.walk_spec (2 * Nat.log 2 (Fintype.card V) + 1) x y (by unfold rank; omega)
  exact ⟨by unfold query; have := h.1; omega,h.2⟩

theorem History.threshold (a : History es s f) (x y : V) (k : ℕ) :
    byTime k (query s x y).value ↔ together k x y (s.tree (f x)) := by
  rw [(a.query_spec x y).2,a.split _ (a.dsu.fixed _)]
  simp

theorem History.first (a : History es s f) (x y : V) (d : ℕ) :
    (query s x y).value = some d ↔
    Connected (es.take d) x y ∧ ∀ k, Connected (es.take k) x y → d ≤ k := by
  have q := (a.query_spec x y).2
  simp only [← q,byTime]
  constructor
  · intro e
    simp [e]
  · rintro ⟨⟨m,h,l⟩,p⟩
    have := p m ⟨m,h,le_rfl⟩
    rw [h,le_antisymm l this]

end AlgorithmAnalysis.Disjoint.Reconstruction
