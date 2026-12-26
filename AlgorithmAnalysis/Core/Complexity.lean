module
public import AlgorithmAnalysis.Core.Joint
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# From event budgets to asymptotic bounds

The index can be the input, a size or a family of instances. Result types
may depend on that index. Correctness holds at every index, including
exceptional small cases. The chosen filter governs only the growth bound.
-/

@[expose] public section
namespace AlgorithmAnalysis.Bounds
open Asymptotics Filter Profile

variable {X Z u I : Type} {Y V : X → Type}

def OrderBound (l : Filter X) (cost bound : X → ℕ) :=
  (fun x => (cost x : ℝ)) =O[l] (fun x => (bound x : ℝ))

def TightBound (l : Filter X) (cost bound : X → ℕ) :=
  (fun x => (cost x : ℝ)) =Θ[l] (fun x => (bound x : ℝ))

structure Verifies (l : Filter X) (f : (x : X) → Measured u (Y x))
    (P : (x : X) → Y x → Prop) (b : X → ℕ) : Prop where
  correct : ∀ x, P x (f x).value
  complexity : OrderBound l (fun x => (f x).cost) b

variable {l : Filter X} {a b c e : X → ℕ}

theorem OrderBound.of_eventually {k : ℕ} (h : ∀ᶠ x in l, a x ≤ k * b x) :
    OrderBound l a b := by
  refine IsBigO.of_bound (k : ℝ) (h.mono fun x le => ?_)
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast le

theorem OrderBound.of_le (l : Filter X) (h : ∀ x, a x ≤ b x) :
    OrderBound l a b := by
  exact OrderBound.of_eventually (k := 1) (Eventually.of_forall fun i => by simpa using h i)

theorem OrderBound.trans (a' : OrderBound l a b) (b' : OrderBound l b c) :
    OrderBound l a c := IsBigO.trans a' b'

theorem OrderBound.add (a' : OrderBound l a b) (b' : OrderBound l c e) :
    OrderBound l (fun i => a i + c i) (fun i => b i + e i) := by
  simpa only [OrderBound,Nat.cast_add,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    using IsBigO.add_add a' b'

theorem OrderBound.scale (a' : OrderBound l a b) (p : ℕ) :
    OrderBound l (fun i => p * a i) b := by
  simpa only [OrderBound,Nat.cast_mul] using IsBigO.const_mul_left a' (p : ℝ)

theorem OrderBound.tight (upper : OrderBound l a b) (lower : OrderBound l b a) :
    TightBound l a b := ⟨upper,lower⟩

variable {f : (x : X) → Measured u (Y x)} {P : (x : X) → Y x → Prop}

theorem Verifies.of_ensures (l : Filter X)
    (h : ∀ x, (f x).Ensures (b x) (P x)) : Verifies l f P b :=
  ⟨fun x => (h x).2,.of_le _ (fun x => (h x).1)⟩

theorem Verifies.of_budget (h : ∀ x, (f x).Ensures (a x) (P x))
    (g : OrderBound l a b) : Verifies l f P b :=
  ⟨fun x => (h x).2,(OrderBound.of_le _ (fun x => (h x).1)).trans g⟩

theorem Verifies.weaken (h : Verifies l f P a) (g : OrderBound l a b) : Verifies l f P b :=
  ⟨h.correct,h.complexity.trans g⟩

theorem Verifies.map (h : Verifies l f P a) (g : (x : X) → Y x → V x)
    {Q : (x : X) → V x → Prop} (step : ∀ x y, P x y → Q x (g x y)) :
    Verifies l (fun x => (f x).map (g x)) Q a :=
  ⟨fun x => step _ _ (h.correct x),h.complexity⟩

theorem Verifies.bind (h : Verifies l f P a) (g : (x : X) → Y x → Measured u (V x))
    {Q : (x : X) → V x → Prop} (step : ∀ x y, P x y → (g x y).Ensures (b x) (Q x)) :
    Verifies l (fun x => (f x).bind (g x)) Q (fun x => a x + b x) :=
  ⟨fun x => (step _ _ (h.correct x)).2,
    h.complexity.add (.of_le _ (fun x => (step _ _ (h.correct x)).1))⟩

theorem Verifies.reprice (h : Verifies l f P a) (v : Type) (p : ℕ) :
    Verifies l (fun x => (f x).reprice v p) P a :=
  ⟨h.correct,h.complexity.scale p⟩

theorem Verifies.comp (h : Verifies l f P a) {l' : Filter Z} {index : Z → X}
    (m : Tendsto index l' l) :
    Verifies l' (fun z => f (index z)) (fun z => P (index z)) (a ∘ index) :=
  ⟨fun z => h.correct (index z),IsBigO.comp_tendsto h.complexity m⟩

/-- For a fixed finite set of counters, bounds in the same asymptotic
class are equivalent to a bound for every fixed nonnegative linear price. -/
theorem all_prices [Fintype I] [DecidableEq I] (l : Filter X) (cost : X → I → ℕ) (b : X → ℕ) :
    (∀ i, OrderBound l (fun x => cost x i) b) ↔
    ∀ w, OrderBound l (fun x => price w (cost x)) b := by
  constructor
  · intro h w
    have per (i : I) : (fun x => (w i : ℝ) * (cost x i : ℝ)) =O[l]
        (fun x => (b x : ℝ)) := IsBigO.const_mul_left (h i) _
    have sum := IsBigO.sum (s := Finset.univ) (A := fun i x => (w i : ℝ) * cost x i)
      (fun i _ => per i)
    refine sum.congr_left fun x => ?_
    simp only [price,Nat.cast_sum,Nat.cast_mul,Finset.sum_apply]
  · intro h i
    simpa [price,Pi.single_apply,ite_mul] using h (Pi.single i 1)

end AlgorithmAnalysis.Bounds
