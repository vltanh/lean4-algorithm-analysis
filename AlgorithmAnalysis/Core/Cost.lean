module
public import Batteries.Data.List.Basic

/-!
# Compositional correctness and cost

A measurement's first parameter names its unit. A computation may sequence
measurements in the same unit. Only explicit charges contribute to the total.
-/

@[expose] public section
namespace AlgorithmAnalysis

/-- A return value and a count in the event unit chosen by the caller. -/
structure Measured (unit : Type) (α : Type) where
  value : α
  cost : Nat

instance {u α : Type} [Repr α] : Repr (Measured u α) where
  reprPrec x _ := f!"\{ value := {repr x.value}, cost := {x.cost} }"

namespace Measured
variable {u α β σ : Type}

/-- Transform the result without charging an event. -/
def map (f : α → β) (x : Measured u α) : Measured u β := ⟨f x.value, x.cost⟩

def bind (x : Measured u α) (f : α → Measured u β) : Measured u β :=
  let y := f x.value
  ⟨y.value, x.cost + y.cost⟩

def pure (a : α) : Measured u α := ⟨a, 0⟩

/-- A single charged operation. The event type fixes the unit of the count. -/
def tick (unit : Type) (result : α) : Measured unit α := ⟨result, 1⟩

/-- Charge a known number of events without changing the result of a later step. -/
def pay (unit : Type) (amount : Nat) : Measured unit Unit := ⟨(), amount⟩

instance : Monad (Measured u) where
  pure := pure
  bind := bind
  map := map

instance : LawfulMonad (Measured u) := LawfulMonad.mk' _
  (id_map := by intros; rfl)
  (pure_bind := by intros; simp [Bind.bind, Pure.pure, bind, pure])
  (bind_assoc := by intros; simp [Bind.bind, bind, Nat.add_assoc])
  (bind_pure_comp := by intros; simp [Bind.bind, Pure.pure, Functor.map, bind, pure, map])

@[simp] theorem tick_value (a : α) : (tick u a).value = a := rfl
@[simp] theorem tick_cost (a : α) : (tick u a).cost = 1 := rfl
@[simp] theorem pay_cost (n : Nat) : (pay u n).cost = n := rfl

@[simp] theorem return_value (a : α) : (Pure.pure a : Measured u α).value = a := rfl
@[simp] theorem return_cost (a : α) : (Pure.pure a : Measured u α).cost = 0 := rfl

@[simp] theorem then_value (x : Measured u α) (f : α → Measured u β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem then_cost (x : Measured u α) (f : α → Measured u β) :
    (x >>= f).cost = x.cost + (f x.value).cost := rfl

@[simp] theorem fmap_value (x : Measured u α) (f : α → β) :
    (f <$> x).value = f x.value := rfl
@[simp] theorem fmap_cost (x : Measured u α) (f : α → β) :
    (f <$> x).cost = x.cost := rfl

/-- Partial results can carry evidence used to budget a continuation. -/
def Ensures (x : Measured u α) (budget : Nat) (post : α → Prop) : Prop :=
  x.cost ≤ budget ∧ post x.value

/-- Convert events to a common unit at a specified nonnegative price. -/
def reprice (target : Type) (price : Nat) (x : Measured u α) : Measured target α :=
  ⟨x.value, price * x.cost⟩

theorem Ensures.reprice {x : Measured u α} {p : α → Prop} {b : Nat}
    (h : x.Ensures b p) (target : Type) (price : Nat) :
    (x.reprice target price).Ensures (price * b) p :=
  ⟨Nat.mul_le_mul_left _ h.1, h.2⟩

theorem Ensures.weaken {x : Measured u α} {p q : α → Prop} {b c : Nat}
    (h : x.Ensures b p) (le : b ≤ c) (imp : ∀ a, p a → q a) : x.Ensures c q :=
  ⟨Nat.le_trans h.1 le, imp _ h.2⟩

theorem Ensures.map {x : Measured u α} {p : α → Prop} {q : β → Prop} {b : Nat}
    (h : x.Ensures b p) (f : α → β) (imp : ∀ a, p a → q (f a)) :
    (x.map f).Ensures b q := ⟨h.1, imp _ h.2⟩

theorem Ensures.bind {x : Measured u α} {p : α → Prop} {q : β → Prop} {b c : Nat}
    (h : x.Ensures b p) (f : α → Measured u β) (next : ∀ a, p a → (f a).Ensures c q) :
    (x.bind f).Ensures (b + c) q :=
  ⟨Nat.add_le_add h.1 (next _ h.2).1, (next _ h.2).2⟩

def fold (step : σ → α → Measured u σ) (s : σ) : List α → Measured u σ
  | [] => pure s
  | a :: l => (step s a).bind fun t => fold step t l

/-- A simulation against an uninstrumented fold with a potential on its states.
The final potential is retained for use in a subsequent phase. -/
theorem amortized (step : σ → α → Measured u σ) (next : σ → α → σ)
    (inv : σ → Prop) (potential : σ → Nat) (charge : α → Nat)
    (localStep : ∀ s a, inv s →
      (step s a).value = next s a ∧ inv (next s a) ∧
      (step s a).cost + potential (next s a) ≤ potential s + charge a)
    (s : σ) (hs : inv s) (l : List α) :
    (fold step s l).value = l.foldl next s ∧ inv (fold step s l).value ∧
    (fold step s l).cost + potential (fold step s l).value ≤
      potential s + (l.map charge).sum := by
  induction l generalizing s with
  | nil => exact ⟨rfl, hs, by simp [fold, pure]⟩
  | cons a l ih =>
    obtain ⟨eq, hi, bound⟩ := localStep s a hs
    obtain ⟨r, keep, cost⟩ := ih _ hi
    simp only [fold, bind, eq, List.foldl_cons, List.map_cons, List.sum_cons]
    exact ⟨r, keep, by omega⟩

/-- Run independent queries in input order. A repeated query incurs its full cost. -/
def batch (f : α → Measured u β) : List α → Measured u (List β)
  | [] => pure []
  | a :: l => (f a).bind fun b => (batch f l).map (b :: ·)

theorem batch_exact (f : α → Measured u β) (l : List α) :
    (batch f l).value = l.map (fun a => (f a).value) ∧
    (batch f l).cost = (l.map (fun a => (f a).cost)).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih => simp [batch, bind, map, ih.1, ih.2]

theorem batch_spec (f : α → Measured u β) (l : List α) (budget : α → Nat)
    (post : α → β → Prop) (one : ∀ a ∈ l, (f a).Ensures (budget a) (post a)) :
    (batch f l).Ensures (l.map budget).sum (List.Forall₂ post l) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, .nil⟩
  | cons a l ih =>
    have head := one a List.mem_cons_self
    have tail := ih (fun x hx => one x (List.mem_cons_of_mem _ hx))
    exact ⟨Nat.add_le_add head.1 tail.1, .cons head.2 tail.2⟩

end Measured
end AlgorithmAnalysis

namespace AlgorithmAnalysis.Measured
variable {u σ α : Type}

/-- A fold whose step costs depend only on the entry being processed. -/
theorem fold_exact (step : σ → α → Measured u σ) (next : σ → α → σ)
    (charge : α → Nat)
    (localStep : ∀ s a, step s a = ⟨next s a, charge a⟩)
    (s : σ) (l : List α) :
    fold step s l = ⟨l.foldl next s, (l.map charge).sum⟩ := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [fold, bind, localStep, ih]

/-- Instrument one event per call to an arbitrary accumulator update. -/
def count (unit : Type) (next : σ → α → σ) (s : σ) (l : List α) : Measured unit σ :=
  fold (fun t a => ⟨next t a, 1⟩) s l

theorem count_exact (unit : Type) (next : σ → α → σ) (s : σ) (l : List α) :
    count unit next s l = ⟨l.foldl next s, l.length⟩ := by
  unfold count
  rw [fold_exact _ next (fun _ => 1) (by intros; rfl)]
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, Nat.add_comm]
end AlgorithmAnalysis.Measured
