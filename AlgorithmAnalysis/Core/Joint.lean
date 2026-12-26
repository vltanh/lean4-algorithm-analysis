module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Measured computations with several event counters

A client names the coordinates and embeds each measurement at its own index.
A linear price commutes with sequencing. For a nonlinear observation the
client can inspect the cumulative vector after sequencing.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I]

def price (w x : I → ℕ) := ∑ i, w i * x i

theorem price_mono (w : I → ℕ) : Monotone (price w) :=
  fun _ _ h => sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

end AlgorithmAnalysis.Profile

namespace AlgorithmAnalysis
open Profile Finset

structure Joint (I α : Type) where
  value : α
  cost : I → ℕ

namespace Joint
variable {I α β u : Type}

def pure (a : α) : Joint I α := ⟨a,0⟩
def map (f : α → β) (x : Joint I α) : Joint I β := ⟨f x.value,x.cost⟩
def bind (x : Joint I α) (f : α → Joint I β) : Joint I β :=
  let y := f x.value
  ⟨y.value, x.cost + y.cost⟩

def atEvent [DecidableEq I] (i : I) (x : Measured u α) : Joint I α :=
  ⟨x.value,Pi.single i x.cost⟩

/-- Record one occurrence of an event, returning the result of that operation. -/
def tick [DecidableEq I] (event : I) (result : α) : Joint I α :=
  atEvent event (Measured.tick Unit result)

/-- Present the result and a caller-selected list of counters in display order. -/
def report (x : Joint I α) (events : List I) :=
  (x.value, events.map fun i => (i, x.cost i))

instance : Monad (Joint I) where
  pure := pure
  bind := bind
  map := map

instance : LawfulMonad (Joint I) := LawfulMonad.mk' _
  (id_map := by intros; rfl)
  (pure_bind := by intros; simp [Bind.bind, Pure.pure, bind, pure])
  (bind_assoc := by intros; simp [Bind.bind, bind, add_assoc])
  (bind_pure_comp := by intros; simp [Bind.bind, Pure.pure, Functor.map, bind, pure, map])

@[simp] theorem tick_value [DecidableEq I] (i : I) (a : α) :
    (tick i a).value = a := rfl

@[simp] theorem tick_cost [DecidableEq I] (i j : I) (a : α) :
    (tick i a).cost j = if j = i then 1 else 0 := by
  simp [tick, atEvent, Pi.single_apply]

@[simp] theorem return_value (a : α) : (Pure.pure a : Joint I α).value = a := rfl
@[simp] theorem return_cost (a : α) : (Pure.pure a : Joint I α).cost = 0 := rfl

@[simp] theorem then_value (x : Joint I α) (f : α → Joint I β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem then_cost (x : Joint I α) (f : α → Joint I β) :
    (x >>= f).cost = x.cost + (f x.value).cost := rfl

@[simp] theorem fmap_value (x : Joint I α) (f : α → β) :
    (f <$> x).value = f x.value := rfl
@[simp] theorem fmap_cost (x : Joint I α) (f : α → β) :
    (f <$> x).cost = x.cost := rfl

def charge (toUnit : Type) (f : (I → ℕ) → ℕ) (x : Joint I α) : Measured toUnit α :=
  ⟨x.value,f x.cost⟩

def Ensures (x : Joint I α) (b : I → ℕ) (P : α → Prop) :=
  x.cost ≤ b ∧ P x.value

theorem Ensures.bind {x : Joint I α} {p : α → Prop} {q : β → Prop} {b c : I → ℕ}
    (h : x.Ensures b p) (f : α → Joint I β) (next : ∀ a, p a → (f a).Ensures c q) :
    (x.bind f).Ensures (b+c) q :=
  ⟨fun i => Nat.add_le_add (h.1 i) ((next _ h.2).1 i),(next _ h.2).2⟩

theorem Ensures.charge {x : Joint I α} {P : α → Prop} {b : I → ℕ}
    (h : x.Ensures b P) (toUnit : Type) {f : (I → ℕ) → ℕ} (m : Monotone f) :
    (x.charge toUnit f).Ensures (f b) P :=
  ⟨m h.1,h.2⟩

theorem charge_bind [Fintype I] (toUnit : Type) (w : I → ℕ)
    (x : Joint I α) (f : α → Joint I β) :
    (x.bind f).charge toUnit (price w) =
      (x.charge toUnit (price w)).bind (fun a => (f a).charge toUnit (price w)) := by
  simp [charge,bind,Measured.bind,price,Nat.mul_add,sum_add_distrib]

theorem charge_atEvent [Fintype I] [DecidableEq I] (toUnit : Type) (w : I → ℕ)
    (i : I) (x : Measured u α) :
    (atEvent i x).charge toUnit (price w) = x.reprice toUnit (w i) := by
  simp [charge,atEvent,Measured.reprice,price,Pi.single_apply,mul_ite]

/-- The same budget covers every monotone test of a deterministic result. -/
theorem ensures_iff {x : Joint I α} {b : I → ℕ} {P : α → Prop} :
    x.Ensures b P ↔ ∀ f, Monotone f → (x.charge Unit f).Ensures (f b) P := by
  refine ⟨fun h _ m => h.charge Unit m,fun h => ⟨fun i => ?_,?_⟩⟩
  · exact (h (fun v => v i) (fun _ _ le => le i)).1
  · exact (h (fun _ => 0) (fun _ _ _ => le_rfl)).2

end Joint
end AlgorithmAnalysis
