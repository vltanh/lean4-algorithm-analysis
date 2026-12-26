module
public import AlgorithmAnalysis.Core
public meta import AlgorithmAnalysis.Core

@[expose] public section
/-! # Select records and price testing and copying separately -/
open AlgorithmAnalysis
namespace CopyIf

inductive Work | test | copy
  deriving DecidableEq, Fintype, Repr

def select {α : Type} (p : α → Bool) : List α → Joint Work (List α)
  | [] => pure []
  | x :: xs => do
    let keep ← Joint.tick .test (p x)
    let ys ← select p xs
    if keep then Joint.tick .copy (x :: ys) else pure ys

def sample := select (· ≥ 10) [12, 4, 15, 8]

#eval sample.report [.test, .copy]
#guard sample.value == [12, 15]
#guard sample.cost .test == 4
#guard sample.cost .copy == 2

theorem select_spec {α : Type} (p : α → Bool) (xs : List α) :
    let run := select p xs
    run.value = xs.filter p ∧ run.cost .test = xs.length ∧ run.cost .copy = run.value.length := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    cases h : p x <;> simp [select, h, ih.1, ih.2.1, ih.2.2, Nat.add_comm]

def weights (a b : Nat) : Work → Nat
  | .test => a
  | .copy => b

def priced {α : Type} (p : α → Bool) (xs : List α) (a b : Nat) :=
  (select p xs).charge Unit (Profile.price (weights a b))

#eval sample.charge Unit (Profile.price (weights 1 5))
#eval sample.charge Unit (Profile.price (weights 2 1))
#guard (sample.charge Unit (Profile.price (weights 1 5))).cost == 14
#guard (sample.charge Unit (Profile.price (weights 2 1))).cost == 10

theorem exact_cost {α : Type} (p : α → Bool) (xs : List α) (a b : Nat) :
    (priced p xs a b).cost = a * xs.length + b * (xs.filter p).length := by
  have s := select_spec p xs
  have keys : (Finset.univ : Finset Work) = {.test,.copy} := by decide
  simp [priced, Joint.charge, Profile.price, keys, weights, s.1, s.2.1, s.2.2]

end CopyIf
