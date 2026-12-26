module
public import AlgorithmAnalysis.Core.Finite
public import AlgorithmAnalysis.Profile.Outcomes
public import AlgorithmAnalysis.Profile.Prices.Tariffs

/-!
# Work of computing a profile

Dominance checks measure the computation of a frontier, independently
of the event budgets represented by its points. Chain coding carries
a running rank to avoid repeating a sum over the axes.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset

inductive Comparison | dominance

section
variable {P : Type} [PartialOrder P] [DecidableLE P] [DecidableEq P]

/-- An exhaustive check evaluates the dominance implication for every opponent. -/
def maximalTest (A : Finset P) (x : P) :=
  (Measured.filterSet (fun y => Measured.tick Comparison
    (decide (x ≤ y → y ≤ x))) A).map (fun B => decide (B = A))

theorem maximalTest_exact (A : Finset P) (x : P) :
    maximalTest A x = ⟨decide (∀ y ∈ A, x ≤ y → y ≤ x), A.card⟩ := by
  simp [maximalTest, Measured.map, Measured.filterSet_exact, Finset.filter_eq_self]
  simp only [imp_iff_not_or]

def measuredPrune (A : Finset P) := Measured.filterSet (maximalTest A) A

theorem measuredPrune_exact (A : Finset P) :
    measuredPrune A = ⟨prune A, A.card^2⟩ := by
  simp [measuredPrune, Measured.filterSet_exact, maximalTest_exact, prune, pow_two]
end

variable {I : Type} [Fintype I]

/-- Prune distinct compatible outcomes after forming their union. -/
def measuredSequence {α β : Type} [DecidableEq β]
    (A : Results I α) (f : α → Results I β) :=
  measuredPrune (A.biUnion fun x => (f x.value).image x.thenDo)

theorem measuredSequence_exact {α β : Type} [DecidableEq β]
    (A : Results I α) (f : α → Results I β) :
    let C := A.biUnion fun x => (f x.value).image x.thenDo
    measuredSequence A f = ⟨sequence A f, C.card^2⟩ :=
  measuredPrune_exact _

inductive AxisUpdate | subtract
inductive TargetUpdate | impose

/-- Each target adds one marginal constraint. Evaluating the resulting
functions is a separate operation. -/
def measuredRates [DecidableEq I] (b : I → ℕ) (l : List (I → ℕ)) :=
  Measured.count TargetUpdate (fun w t => impose b t w) 0 l.reverse

theorem measuredRates_exact [DecidableEq I] (b : I → ℕ) (l : List (I → ℕ)) :
    measuredRates b l = ⟨rates b l, l.length⟩ := by
  rw [measuredRates, Measured.count_exact, List.length_reverse, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [Measured.mk.injEq] at ih
    rw [rates, List.foldr_cons, ih.1]

variable [DecidableEq I]
open Box

/-- Pass the total of the residual point down the recursion. A repeated
axis has a zero coordinate and leaves the residual rank unchanged. -/
def codeFrom : List I → (I → ℕ) → (I → ℕ) → ℕ → Measured AxisUpdate (List ℕ × ℕ)
  | [], _, _, _ => .pure ([], 0)
  | i::l, b, x, r =>
    (Measured.tick AxisUpdate (r - x i)).bind fun rank =>
      (codeFrom l (zeroAt b i) (zeroAt x i) rank).map fun (key, low) =>
        let t := min (rank - low) (b i - x i)
        (t :: key, low + t)

theorem codeFrom_exact (l : List I) (b x : I → ℕ) :
    codeFrom l b x (total x) = ⟨chainCode l b x, l.length⟩ := by
  induction l generalizing b x with
  | nil => rfl
  | cons i l ih =>
    have rank : total x - x i = total (zeroAt x i) := by
      have := total_zeroAt x i
      omega
    simp [codeFrom, Measured.bind, rank, ih, Measured.map, chainCode, Nat.add_comm]

def measuredCode (l : List I) (b x : I → ℕ) := codeFrom l b x (total x)

theorem measuredCode_exact (l : List I) (b x : I → ℕ) :
    measuredCode l b x = ⟨chainCode l b x, l.length⟩ :=
  codeFrom_exact l b x

end AlgorithmAnalysis.Profile
