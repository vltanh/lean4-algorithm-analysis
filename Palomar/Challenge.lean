module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Joint cost bounds and local certificates

One outcome must cover all counters simultaneously. A price reads an
outcome set by taking a maximum, with a separate bottom value for the
empty set. A finite execution can stop at any acceptable exit. Quantifying
over those executions need not bound the length of all executions.
-/

@[expose] public section
open Finset

namespace AlgorithmAnalysis

structure Joint (I α : Type) where
  value : α
  cost : I → ℕ

namespace Profile
variable {P : Type} [PartialOrder P] {k : ℕ}

def Covered (A B : Finset P) : Prop := ∀ x ∈ A, ∃ y ∈ B, x ≤ y
def Thin (A : Finset P) := ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y
def WidthLE (U : Finset P) (k : ℕ) := ∀ A ⊆ U, Thin A → A.card ≤ k
def prune [DecidableLE P] (A : Finset P) := A.filter fun x => ∀ y ∈ A, x ≤ y → y ≤ x

def score (f : P → ℕ) (A : Finset P) := A.sup fun x => f x + 1
def Exposes (U : Finset P) (f : P → ℕ) (x : P) := ∀ y ∈ U, f x ≤ f y → x ≤ y
def Tests (F : Fin k → P → ℕ) (A B : Finset P) := ∀ i, score (F i) A ≤ score (F i) B
def Adequate (U : Finset P) (F : Fin k → P → ℕ) :=
  ∀ A ⊆ U, ∀ B ⊆ U, Tests F A B ↔ Covered A B
def Supports (U : Finset P) (K : (P → ℕ) → Prop) (k : ℕ) :=
  ∃ F : Fin k → P → ℕ, (∀ i, K (F i)) ∧ Adequate U F

section Prices
variable {I α : Type} [Fintype I]

def total (x : I → ℕ) := ∑ i, x i
def price (w x : I → ℕ) := ∑ i, w i * x i
def cap (t x : I → ℕ) := ∑ i, min (t i) (x i)
def LinearPrice (f : (I → ℕ) → ℕ) := ∃ w, f = price w
def SingleCap (f : (I → ℕ) → ℕ) := ∃ t, f = cap t
def Diminishing (f : (I → ℕ) → ℕ) :=
  ∀ x y, x ≤ y → ∀ z, f (y+z) + f x ≤ f (x+z) + f y
def Limited (b : I → ℕ) (r : ℕ) (f : (I → ℕ) → ℕ) :=
  Monotone f ∧ Diminishing f ∧ f b ≤ r
def bits (b : I → ℕ) := univ.filter fun i => b i = 1

abbrev Results (I α : Type) := Finset (Joint I α)
def observe (A : Results I α) (K : α → Finset (I → ℕ)) (t : I → ℕ) :=
  A.sup fun x => (K x.value).sup fun y => cap t (x.cost + y) + 1

abbrev Rates (I : Type) := I → ℕ → ℕ
def fee (w : Rates I) (x : I → ℕ) := ∑ i, ∑ r ∈ range (x i), w i r
def digits (p : I → ℕ) : List (I → ℕ) → ℕ
  | [] => 1
  | t::ts => (total t - total p + 1) * digits t ts
def UnitSteps (p b : I → ℕ) : List (I → ℕ) → Prop
  | [] => p = b
  | t::ts => total t ≤ total p + 1 ∧ UnitSteps t b ts

variable [DecidableEq I]

def box (b : I → ℕ) : Finset (I → ℕ) := Fintype.piFinset (fun i => range (b i+1))
def middle (b : I → ℕ) := (box b).filter fun x => total x = total b / 2

def Saturated (b : I → ℕ) (f : (I → ℕ) → ℕ) :=
  ∀ r ≤ total b, ∃ p ≤ b, total p = r ∧ Exposes (box b) f p

def Box.zeroAt (x : I → ℕ) (i : I) := Function.update x i 0

def Saturated.positional (b : I → ℕ) : List I → I → ℕ
  | [] => 0
  | i :: l =>
    let c := Box.zeroAt b i
    let w := positional c l
    Function.update w i (price w c + 1)

/-- The reward left on coordinates other than `i`, above target `t`. -/
def room (b t : I → ℕ) (w : Rates I) (i : I) :=
  ∑ j ∈ univ.erase i, ∑ r ∈ range (b j - t j), w j (t j + r)
def impose (b t : I → ℕ) (w : Rates I) : Rates I := fun i r =>
  if r < t i then max (w i r) (room b t w i + 1) else w i r
def rates (b : I → ℕ) : List (I → ℕ) → Rates I
  | t::ts => impose b t (rates b ts)
  | [] => 0

def Fits (b : I → ℕ) (r k : ℕ) :=
  ∃ C : Fin k → List (I → ℕ),
    (∀ i, (C i).Pairwise (· ≤ ·) ∧ (∀ x ∈ C i, x ≤ b) ∧ fee (rates b (C i)) b ≤ r) ∧
    ∀ x ≤ b, ∃! i, x ∈ C i

end Prices

structure System (S I : Type) where
  accepts : S → Prop
  edge : S → (I → ℕ) → S → Prop

namespace System
variable {S I : Type}

inductive Run (M : System S I) : S → ℕ → (I → ℕ) → Prop
  | stop {s : S} (h : M.accepts s) : Run M s 0 0
  | step {s t : S} {a b : I → ℕ} {k : ℕ} (e : M.edge s a t) (r : Run M t k b) : Run M s (k+1) (a+b)

abbrev Table (S I : Type) := S → Finset (I → ℕ)
abbrev Rank (S I : Type) := S → (I → ℕ) → ℕ

structure Exact (M : System S I) (F : Table S I) : Prop where
  thin : ∀ s, Thin (F s)
  upper : ∀ {s : S} {n : ℕ} {v : I → ℕ}, M.Run s n v → ∃ w ∈ F s, v ≤ w
  attained : ∀ s, ∀ v ∈ F s, ∃ n, M.Run s n v

structure Closed (M : System S I) (F : Table S I) : Prop where
  stop : ∀ s, M.accepts s → ∃ v ∈ F s, (0 : I → ℕ) ≤ v
  step : ∀ s a t, M.edge s a t → ∀ v ∈ F t, ∃ w ∈ F s, a + v ≤ w

structure Certificate (M : System S I) (F : Table S I) (r : Rank S I) : Prop where
  thin : ∀ s, Thin (F s)
  closed : M.Closed F
  justify : ∀ s, ∀ v ∈ F s, (M.accepts s ∧ v = 0) ∨
    ∃ a t w, M.edge s a t ∧ w ∈ F t ∧ v = a+w ∧ r t w < r s v

structure Through (M : System S I) (k : ℕ) (F : Table S I) : Prop where
  thin : ∀ s, Thin (F s)
  upper : ∀ {s : S} {n : ℕ} {v : I → ℕ}, M.Run s n v → n < k → ∃ w ∈ F s, v ≤ w
  attained : ∀ s, ∀ v ∈ F s, ∃ n < k, M.Run s n v

inductive Segment (M : System S I) : S → (I → ℕ) → S → Prop
  | nil {s : S} : Segment M s 0 s
  | step {s t z : S} {a b : I → ℕ} (e : M.edge s a t) (q : Segment M t b z) :
      Segment M s (a+b) z

def Reaches (M : System S I) (s t : S) := ∃ a, M.Segment s a t
def Pump (M : System S I) (s : S) (i : I) :=
  ∃ t, M.Reaches s t ∧ (∃ c, M.Segment t c t ∧ 0 < c i) ∧ ∃ k v, M.Run t k v
def Unbounded (M : System S I) (s : S) (i : I) :=
  ∀ m : ℕ, ∃ k v, M.Run s k v ∧ m ≤ v i

end System

structure Network (n : ℕ) (I : Type) where
  exit : Fin n → Bool
  row : Fin n → List ((I → ℕ) × Fin n)

def Network.system {I : Type} {n : ℕ} (N : Network n I) : System (Fin n) I where
  accepts s := N.exit s = true
  edge s a t := (a,t) ∈ N.row s

end Profile
end AlgorithmAnalysis

open AlgorithmAnalysis AlgorithmAnalysis.Profile

namespace CostChallenge
section Orders
variable {P : Type} [PartialOrder P]

theorem exposure (U : Finset P) {k : ℕ} (F : Fin k → P → ℕ) (m : ∀ i, Monotone (F i)) :
    Adequate U F ↔ ∀ x ∈ U, ∃ i, Exposes U (F i) x := by
  sorry

theorem width (U : Finset P) (k : ℕ) : Supports U Monotone k ↔ WidthLE U k := by
  sorry

theorem fixed [DecidableLE P] (A : Finset P) (k : ℕ) :
    (∃ F : Fin k → P → ℕ, (∀ i, Monotone (F i)) ∧
      ∀ B, Tests F A B ↔ Covered A B) ↔ (prune A).card ≤ k := by
  sorry

end Orders

section Prices
variable {I : Type} [Fintype I]

/-- A continuation can inspect the result and return any finite set of extra costs. -/
theorem contexts {α : Type} (A B : Results I α) :
    (∀ x ∈ A, ∃ y ∈ B, x.value = y.value ∧ x.cost ≤ y.cost) ↔
    ∀ K : α → Finset (I → ℕ), ∀ t, observe A K t ≤ observe B K t := by
  sorry

variable [DecidableEq I]

theorem linear (b : I → ℕ) (k : ℕ) :
    Supports (box b) LinearPrice k ↔
      ((∀ i, b i ≤ 1) ∧ (middle b).card ≤ k) ∨
      ∃ i, 2 ≤ b i ∧ (∀ j, j ≠ i → b j ≤ 1) ∧ 2 ^ (bits b).card ≤ k := by
  sorry

theorem capped (b : I → ℕ) (k : ℕ) :
    Supports (box b) SingleCap k ↔
      (∏ i, (b i + 1)) ≤ k + (∑ i, (b i - 1)) + (if b = 0 then 0 else 1) := by
  sorry

/-- The competitor need not be separable. Its value at zero is retained. -/
theorem least (b : I → ℕ) (l : List (I → ℕ))
    (chain : l.Pairwise (· ≤ ·)) (fit : ∀ t ∈ l, t ≤ b) :
    let p := fee (rates b l)
    Monotone p ∧ Diminishing p ∧ (∀ t ∈ l, ∀ y, p t ≤ p y → t ≤ y) ∧
    ∀ f, Monotone f → Diminishing f → (∀ t ∈ l, Exposes (box b) f t) →
      ∀ y, f 0 + p y ≤ f y := by
  sorry

theorem magnitude (b : I → ℕ) (l : List (I → ℕ))
    (chain : l.Pairwise (· ≤ ·)) (fit : ∀ t ∈ l, t ≤ b) :
    let p := fee (rates b l)
    p b + 1 ≤ digits 0 l ∧ digits 0 l ≤ 2 ^ total b ∧
    ((∀ i, b i ≤ 1) → p b + 1 = digits 0 l) ∧
    (p b + 1 = 2 ^ total b ↔ (∀ i, b i ≤ 1) ∧ UnitSteps 0 b l) := by
  sorry

theorem prices (b : I → ℕ) (k : ℕ) :
    Supports (box b) (fun f => Monotone f ∧ Diminishing f) k ↔ (middle b).card ≤ k := by
  sorry

theorem limited (b : I → ℕ) (r k : ℕ) : Supports (box b) (Limited b r) k ↔ Fits b r k := by
  sorry

theorem extremes (b : I → ℕ) (r k : ℕ) :
    ((∃ j, Supports (box b) (Limited b r) j) ↔ total b ≤ r) ∧
    (Supports (box b) (Limited b (2^total b - 1)) k ↔ (middle b).card ≤ k) := by
  sorry

theorem tradeoff (b : I → ℕ) (r k : ℕ) (small : ∀ i, b i ≤ 1)
    (h : Supports (box b) (Limited b r) k) :
    2 ^ total b ≤ 1 + k * Nat.log 2 (r+1) ∧
    (k = (middle b).card → (total b / 2 + 1) * (total b - total b / 2 + 1) ≤ r + 1) := by
  sorry

theorem saturation (b : I → ℕ) :
    (∀ f, Saturated b f → Diminishing f → f 0 + (∏ i, (b i + 1)) ≤ f b + 1) ∧
    ∀ axes : List I, (∀ i, b i ≠ 0 → i ∈ axes) →
      let p := price (Saturated.positional b axes)
      Saturated b p ∧ Diminishing p ∧ p b + 1 = ∏ i, (b i + 1) := by
  sorry

theorem rigidity (b : I → ℕ) (f : (I → ℕ) → ℕ) (sat : Saturated b f) (d : Diminishing f) :
    (f 0 + (∏ i, (b i + 1)) = f b + 1 → Set.InjOn f (box b)) ∧
    (f 0 + (∏ i, (b i + 1)) = f b + 1 ↔
      ∃ axes, axes.Nodup ∧ (∀ j, j ∈ axes ↔ 0 < b j) ∧
        ∀ x ≤ b, f x = f 0 + price (Saturated.positional b axes) x) := by
  sorry

end Prices

section Executions
open AlgorithmAnalysis.Profile.System
variable {S I : Type}

theorem ranked (M : AlgorithmAnalysis.Profile.System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r ∧
      ∀ s, ∀ v ∈ F s, M.Run s (r s v) v ∧ ∀ k, M.Run s k v → r s v ≤ k := by
  sorry

theorem shortRanks [Fintype S] (M : AlgorithmAnalysis.Profile.System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r ∧ ∀ s, ∀ v ∈ F s, r s v < Fintype.card S := by
  sorry

/-- Horizon k includes all successful runs with fewer than k transitions. -/
theorem horizons [Fintype I] {n : ℕ} (N : Network n I) :
    let M := N.system
    ∃ F G, M.Through n F ∧ M.Through (n+1) G ∧ ∀ s,
      ((∀ t, M.Reaches s t → F t = G t) ↔ ∀ i, ¬ M.Unbounded s i) ∧
      (∀ J : I → Prop, (∀ t, M.Reaches s t → ∀ v ∈ G t, ∃ w ∈ F t, ∀ i, J i → v i ≤ w i) ↔
        ∀ i, J i → ¬ M.Unbounded s i) ∧
      ∀ i, (M.Pump s i ↔ M.Unbounded s i) ∧
        ((∀ t, M.Reaches s t → score (· i) (G t) ≤ score (· i) (F t)) ↔ ¬ M.Unbounded s i) := by
  sorry

end Executions
end CostChallenge
