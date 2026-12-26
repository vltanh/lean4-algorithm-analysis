module
public import AlgorithmAnalysis.Core.Assign
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Search over finite constraints

The test of a partial assignment is allowed to reject a candidate only when
every completion fails. The returned assignment is total, even when the
variable or value type is empty.
-/

@[expose] public section
namespace AlgorithmAnalysis.Assign
variable {α β : Type}

structure Problem (α β : Type) where
  domain : α → List β
  check : (α → Option β) → Bool

namespace Problem
variable (p : Problem α β)

/-- The check may leave a violation undetected until the last variable. -/
def Safe :=
  ∀ (f : α → β), p.check (some ∘ f) = true → ∀ a : α → Option β,
    (∀ x y, a x = some y → y = f x) → p.check a = true

def Solution (f : α → β) :=
  (∀ x, f x ∈ p.domain x) ∧ p.check (some ∘ f) = true

variable [DecidableEq α]

def rule : Rule α β (α → Option β) where
  domain := p.domain
  extend := fun x y a =>
    let b := Function.update a x (some y)
    if p.check b then some b else none
  finish := p.check

theorem next {x : α} {y : β} {a b : α → Option β} :
    p.rule.extend x y a = some b ↔
    b = Function.update a x (some y) ∧ p.check b = true := by
  dsimp [rule]
  split
  · rename_i h
    exact ⟨fun e => ⟨(Option.some.inj e).symm, Option.some.inj e ▸ h⟩,
      fun ⟨e,_⟩ => congrArg some e.symm⟩
  · rename_i h
    exact ⟨fun e => by contradiction,fun ⟨e,y⟩ => (h (e ▸ y)).elim⟩

variable [Fintype α]

def result (a : α → Option β) : Option (α → β) :=
  if h : ∀ x, (a x).isSome then some (fun x => (a x).get (h x)) else none

def solve (l : List α) :=
  (p.rule.run l (fun _ => none)).map (fun o => o.bind result)

omit [DecidableEq α] in
theorem result_spec {a : α → Option β} {f : α → β} :
    result a = some f ↔ a = some ∘ f := by
  unfold result
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact funext fun x => (Option.some_get (h x)).symm
    · rintro rfl
      rfl
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    rintro rfl
    exact h (fun _ => rfl)

omit [Fintype α] in
private theorem full (l : List α) (all : ∀ x, x ∈ l)
    {a : α → Option β} (yes : (p.rule.run l (fun _ => none)).value = some a) :
    p.check a = true ∧ ∀ x, ∃ y ∈ p.domain x, a x = some y := by
  let P (xs : List α) (t : α → Option β) :=
    ∀ x, (x ∈ xs ∧ t x = none) ∨ ∃ y ∈ p.domain x, t x = some y
  refine p.rule.sound P (fun u => p.check u = true ∧ ∀ x, ∃ y ∈ p.domain x, u x = some y) ?_ ?_ (fun x => Or.inl ⟨all x,rfl⟩) yes
  · intro x xs s h b hb t e z
    obtain ⟨rfl,_⟩ := p.next.mp e
    by_cases eq : z = x
    · subst z
      exact Or.inr ⟨b,hb,Function.update_self ..⟩
    rw [Function.update_of_ne eq]
    rcases h z with ⟨hz,hz'⟩ | u
    · exact Or.inl ⟨(List.mem_cons.mp hz).resolve_left eq,hz'⟩
    · exact Or.inr u
  · intro s h done
    exact ⟨done,fun x => (h x).resolve_left (fun hx => List.not_mem_nil hx.1)⟩

theorem solve_spec (safe : p.Safe) (l : List α) (all : ∀ x, x ∈ l) :
    (p.solve l).Ensures (p.rule.limit l) fun o =>
      (∀ f, o = some f → p.Solution f) ∧ (o = none ↔ ¬∃ f, p.Solution f) := by
  have sound (f) (yes : (p.solve l).value = some f) : p.Solution f := by
    obtain ⟨a,ha,hit⟩ := Option.bind_eq_some_iff.mp yes
    obtain rfl := result_spec.mp hit
    obtain ⟨ok,mem⟩ := p.full l all ha
    refine ⟨fun x => ?_,ok⟩
    obtain ⟨b,hb,e⟩ := mem x
    exact (Option.some.inj e).symm ▸ hb
  refine ⟨(p.rule.run_spec l _).1,sound,?_,?_⟩
  · rintro no ⟨f,mem,ok⟩
    let P (_ : List α) (s : α → Option β) := ∀ x y, s x = some y → y = f x
    have step : ∀ x xs s, P (x :: xs) s →
        ∃ b ∈ p.rule.domain x, ∃ t, p.rule.extend x b s = some t ∧ P xs t := by
      intro x xs s h
      let t := Function.update s x (some (f x))
      have keep : P xs t := by
        intro z y e
        by_cases eq : z = x
        · subst z
          simpa [t,eq_comm] using e
        · exact h z y (by simpa [t,eq] using e)
      exact ⟨f x,mem x,t,p.next.mpr ⟨rfl,safe f ok t keep⟩,keep⟩
    obtain ⟨u,hit⟩ := p.rule.complete P step (fun s h => safe f ok s h)
      (xs := l) (s := fun _ => none) (fun _ _ h => by contradiction)
    have total (x) : (u x).isSome = true :=
      Option.isSome_iff_exists.mpr (by
        obtain ⟨y,_,h⟩ := (p.full l all hit).2 x
        exact ⟨y,h⟩)
    simp [solve,Measured.map,hit,result,total] at no
  · intro infeasible
    cases h : (p.solve l).value with
    | none => rfl
    | some f => exact (infeasible ⟨f,sound f h⟩).elim

end Problem

namespace Binary
variable {n m : ℕ}

abbrev Test (n m : ℕ) := Fin n → Fin m → Fin n → Fin m → Bool

/-- Diagonal constraints can express a unary condition. -/
def Satisfies (r : Test n m) (f : Fin n → Fin m) :=
  ∀ i j, r i (f i) j (f j) = true

def check (r : Test n m) (a : Fin n → Option (Fin m)) (i j : Fin n) :=
  match a i, a j with
  | some x, some y => r i x j y
  | _, _ => true

def constraints (r : Test n m) : Problem (Fin n) (Fin m) :=
  ⟨fun _ => List.finRange m, fun a => decide (∀ i j, check r a i j = true)⟩

theorem check_full (r : Test n m) (f : Fin n → Fin m) :
    (constraints r).check (some ∘ f) = true ↔ Satisfies r f := by
  exact decide_eq_true_iff

theorem safe (r : Test n m) : (constraints r).Safe := by
  intro f h a part
  have sat := (check_full _ _).mp h
  apply decide_eq_true
  intro i j
  cases hi : a i <;> cases hj : a j <;> simp [check,hi,hj]
  rw [part i _ hi, part j _ hj]
  exact sat i j

def solve (r : Test n m) := (constraints r).solve (List.finRange n)

theorem solve_spec (r : Test n m) :
    (solve r).Ensures (budget m n) fun o =>
      (∀ f, o = some f → Satisfies r f) ∧ (o = none ↔ ¬∃ f, Satisfies r f) := by
  have eq (f) : (constraints r).Solution f ↔ Satisfies r f :=
    ⟨fun u => (check_full r f).mp u.2,
      fun u => ⟨fun i => List.mem_finRange _,(check_full r f).mpr u⟩⟩
  have lim := (constraints r).rule.limit_eq (List.finRange n) m
    (fun _ _ => List.length_finRange)
  rw [List.length_finRange] at lim
  have h := (constraints r).solve_spec (safe r) (List.finRange n) List.mem_finRange
  simp_rw [eq,lim] at h
  exact h

end Binary
end AlgorithmAnalysis.Assign
