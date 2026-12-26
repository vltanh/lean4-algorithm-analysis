module
public import AlgorithmAnalysis.Core.Permute

/-!
# Finite domain search with pruning

Each variable has an ordered list of candidate values. A partial assignment
can carry a cache or a witness. The search pays for every attempted extension
and every terminal test. A rejected extension discards its entire subtree.
-/

@[expose] public section
namespace AlgorithmAnalysis.Assign
open Permute (Test first first_some first_none first_bound first_reject)

variable {α β σ : Type}

/-- A domain may be empty, contain repeats or depend on the variable. -/
structure Rule (α β σ : Type) where
  domain : α → List β
  extend : α → β → σ → Option σ
  finish : σ → Bool

def budget (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => m * (1+budget m n)

theorem budget_mono {a b : ℕ} (h : a ≤ b) (n : ℕ) : budget a n ≤ budget b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [budget,budget]
    exact Nat.mul_le_mul h (Nat.add_le_add_left ih _)

theorem budget_length {m a b : ℕ} (hm : 0 < m) (h : a ≤ b) :
    budget m a ≤ budget m b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [budget]
    exact Nat.le_trans (Nat.le_trans ih (Nat.le_add_left _ 1))
      (Nat.le_mul_of_pos_left _ hm)

theorem budget_one (n : ℕ) : budget 1 n = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [budget, ih, Nat.add_comm]

theorem budget_bound (m n : ℕ) (hm : 2 ≤ m) :
    m^n ≤ budget m n ∧ budget m n + 2 ≤ 3 * m^n := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget, Nat.pow_succ, Nat.mul_comm _ m, ← Nat.mul_assoc,
      Nat.mul_comm 3 m, Nat.mul_assoc]
    refine ⟨Nat.mul_le_mul_left _ (Nat.le_trans ih.1 (Nat.le_add_left _ _)),?_⟩
    have h := Nat.mul_le_mul_left m ih.2
    rw [Nat.mul_add] at h ⊢
    omega

namespace Rule
variable (r : Rule α β σ)

/-- Full search tree with a terminal test at every leaf. -/
def limit : List α → ℕ
  | [] => 1
  | x::xs => (r.domain x).length * (1 + limit xs)

def run : List α → σ → Measured Test (Option σ)
  | [], s => ⟨if r.finish s then some s else none,1⟩
  | a::xs, s =>
    first (fun b => (Measured.mk (r.extend a b s) 1).bind fun z =>
      match z with
      | none => .pure none
      | some t => run xs t) (r.domain a)

/-- Attainment disregards the order in which the options are tried. -/
def Reaches : List α → σ → σ → Prop
  | [], s, u => r.finish s = true ∧ u = s
  | a::xs, s, u => ∃ b ∈ r.domain a, ∃ t, r.extend a b s = some t ∧ Reaches xs t u

theorem limit_bound (xs : List α) (m : ℕ) (small : ∀ a ∈ xs, (r.domain a).length ≤ m) :
    r.limit xs ≤ budget m xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [limit,List.length_cons,budget]
    exact Nat.mul_le_mul (small a List.mem_cons_self)
      (Nat.add_le_add_left (ih fun b hb => small b (List.mem_cons_of_mem _ hb)) _)

theorem limit_eq (xs : List α) (m : ℕ) (size : ∀ a ∈ xs, (r.domain a).length = m) :
    r.limit xs = budget m xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [limit, List.length_cons, budget, size a List.mem_cons_self,
      ih (fun b hb => size b (List.mem_cons_of_mem _ hb))]

theorem run_spec (xs : List α) (s : σ) :
    (r.run xs s).Ensures (r.limit xs) (fun o =>
      (∀ t, o = some t → r.Reaches xs s t) ∧
      (o = none ↔ ¬∃ t, r.Reaches xs s t)) := by
  induction xs generalizing s with
  | nil =>
    cases e : r.finish s <;>
      simp [run,e,limit,Reaches,Measured.Ensures,eq_comm]
  | cons a xs ih =>
    let f (b : β) : Measured Test (Option σ) :=
      (Measured.mk (r.extend a b s) 1).bind fun z =>
        match z with
        | none => .pure none
        | some t => r.run xs t
    have sound (u : σ) (ok : (first f (r.domain a)).value = some u) :
        r.Reaches (a::xs) s u := by
      obtain ⟨b,hb,h⟩ := first_some ok
      cases e : r.extend a b s with
      | none => simp [f,e,Measured.bind,Measured.pure] at h
      | some t =>
        simp [f,e,Measured.bind] at h
        exact ⟨b,hb,t,e,(ih t).2.1 u h⟩
    rw [run,limit]
    refine ⟨first_bound f _ _ ?_,sound,?_⟩
    · intro b _
      cases e : r.extend a b s with
      | none => simp [f,e,Measured.bind,Measured.pure]
      | some t => simpa [f,e,Measured.bind] using (ih t).1
    · change (first f (r.domain a)).value = none ↔ _
      constructor
      · rintro h ⟨u,b,hb,t,e,reach⟩
        have no := (first_none _ _).mp h b hb
        simp [f,e,Measured.bind] at no
        exact (ih t).2.2.mp no ⟨u,reach⟩
      · intro bad
        cases out : (first f (r.domain a)).value with
        | none => rfl
        | some t => exact (bad ⟨t,sound t out⟩).elim

/-- A forward invariant for successful searches. -/
theorem sound (P : List α → σ → Prop) (Q : σ → Prop)
    (step : ∀ a xs s, P (a::xs) s → ∀ b ∈ r.domain a,
      ∀ t, r.extend a b s = some t → P xs t)
    (done : ∀ s, P [] s → r.finish s = true → Q s)
    {xs : List α} {s u : σ} (start : P xs s) (hit : (r.run xs s).value = some u) :
    Q u := by
  have path := (r.run_spec xs s).2.1 u hit
  clear hit
  induction xs generalizing s with
  | nil =>
    obtain ⟨h,rfl⟩ := path
    exact done _ start h
  | cons a xs ih =>
    obtain ⟨b,hb,t,e,p⟩ := path
    exact ih (step a xs s start b hb t e) p

/-- To prove completeness for a witness, preserve a compatible partial state
at some branch of each variable. No reasoning about failed alternatives is needed. -/
theorem complete (P : List α → σ → Prop)
    (step : ∀ a xs s, P (a::xs) s →
      ∃ b ∈ r.domain a, ∃ t, r.extend a b s = some t ∧ P xs t)
    (done : ∀ s, P [] s → r.finish s = true)
    {xs : List α} {s : σ} (start : P xs s) : ∃ u, (r.run xs s).value = some u := by
  have feasible : ∃ u, r.Reaches xs s u := by
    induction xs generalizing s with
    | nil => exact ⟨s,done s start,rfl⟩
    | cons a xs ih =>
      obtain ⟨b,hb,t,e,p⟩ := step a xs s start
      obtain ⟨u,path⟩ := ih p
      exact ⟨u,b,hb,t,e,path⟩
  cases out : (r.run xs s).value with
  | some u => exact ⟨u,rfl⟩
  | none => exact ((r.run_spec xs s).2.2.mp out feasible).elim

/-- Total extension followed by uniform rejection realizes the whole budget. -/
theorem exhaustive (xs : List α) (s : σ)
    (extend : ∀ a ∈ xs, ∀ b ∈ r.domain a, ∀ t, ∃ u, r.extend a b t = some u)
    (reject : ∀ t, r.finish t = false) :
    r.run xs s = ⟨none,r.limit xs⟩ := by
  induction xs generalizing s with
  | nil => simp [run,limit,reject]
  | cons a xs ih =>
    rw [run,limit]
    apply first_reject
    intro b hb
    obtain ⟨u,ok⟩ := extend a List.mem_cons_self b hb s
    have h := ih u (fun x hx => extend x (List.mem_cons_of_mem _ hx))
    simp [Measured.bind,ok,h]

end Rule
end AlgorithmAnalysis.Assign
