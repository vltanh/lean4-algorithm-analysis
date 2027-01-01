module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic

/-!
# Matching nested delimiters

The stack holds opening labels in reverse order. The grammar decomposes
a balanced word at its first matched pair. Scanning stops on a mismatch
or an unmatched closing symbol. Unclosed openings are detected at the end.
-/

@[expose] public section
namespace AlgorithmAnalysis.Delimiters
open Measured
variable {α : Type}

inductive Token (α : Type) where
  | left (a : α)
  | right (a : α)
  deriving DecidableEq, Repr

open Token

inductive Balanced : List (Token α) → Prop
  | nil : Balanced []
  | pair (a : α) {inner rest : List (Token α)} (inside : Balanced inner)
      (after : Balanced rest) : Balanced (left a :: (inner ++ right a :: rest))

/-- What remains to be read when a stack of unmatched openings is pending. -/
def Completion : List α → List (Token α) → Prop
  | [], xs => Balanced xs
  | a :: s, xs => ∃ u v, xs = u ++ right a :: v ∧ Balanced u ∧ Completion s v

theorem Completion.prepend (a : α) {s : List α} {inside rest : List (Token α)}
    (h : Balanced inside) (ok : Completion s rest) :
    Completion s (left a :: (inside ++ right a :: rest)) := by
  cases s with
  | nil => exact Balanced.pair _ h ok
  | cons b s =>
    obtain ⟨u,v,rfl,bal,more⟩ := ok
    exact ⟨_,v, by simp, .pair a h bal, more⟩

inductive Read where | token
variable [DecidableEq α]

def scan (s : List α) : List (Token α) → Measured Read Bool
  | [] => Measured.pure s.isEmpty
  | left a :: xs => (pay Read 1).bind fun _ => scan (a :: s) xs
  | right a :: xs => (pay Read 1).bind fun _ =>
    match s with
    | [] => Measured.pure false
    | b :: tail => if b = a then scan tail xs else Measured.pure false

def check (xs : List (Token α)) := scan [] xs

theorem scan_cost (s : List α) (xs : List (Token α)) :
    (scan s xs).cost ≤ xs.length ∧
    ((scan s xs).value = true → (scan s xs).cost = xs.length) := by
  induction xs generalizing s with
  | nil => simp [scan, Measured.pure]
  | cons x xs ih =>
    have step (t : List α) :
        1 + (scan t xs).cost ≤ xs.length + 1 ∧
        ((scan t xs).value = true → 1 + (scan t xs).cost = xs.length + 1) :=
      ⟨by have := (ih t).1; omega, fun h => by rw [(ih t).2 h, Nat.add_comm]⟩
    cases x with
    | left a => exact step (a :: s)
    | right a =>
      cases s with
      | nil => simp [scan, pay, Measured.bind, Measured.pure]
      | cons b s =>
        by_cases h : b = a
        · simpa [scan, h, Measured.bind, pay] using step s
        · simp [scan, h, pay, Measured.bind, Measured.pure]

theorem scan_completion (s : List α) (xs : List (Token α)) (h : (scan s xs).value = true) :
    Completion s xs := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | nil => exact Balanced.nil
    | cons => simp [scan, Measured.pure] at h
  | cons x xs ih =>
    cases x with
    | left a =>
      obtain ⟨u,v,rfl,bal,rest⟩ := ih (a :: s) h
      exact Completion.prepend a bal rest
    | right a =>
      cases s with
      | nil => simp [scan, Measured.bind, Measured.pure] at h
      | cons b s =>
        by_cases e : b = a
        · subst b
          exact ⟨[],xs,rfl,.nil,ih s (by simpa [scan, Measured.bind] using h)⟩
        · simp [scan, Measured.bind, Measured.pure, e] at h

theorem Balanced.append_scan {xs : List (Token α)} (ok : Balanced xs)
    (s : List α) (ys : List (Token α)) : (scan s (xs ++ ys)).value = (scan s ys).value := by
  induction ok generalizing s ys with
  | nil => rfl
  | pair a inner after ih₁ ih₂ =>
    simp [scan, Measured.bind, ih₁, ih₂]

theorem check_spec (xs : List (Token α)) :
    ((check xs).value = true ↔ Balanced xs) ∧ (check xs).cost ≤ xs.length ∧
    ((check xs).value = true → (check xs).cost = xs.length) := by
  refine ⟨⟨scan_completion [] xs, ?_⟩, scan_cost [] xs⟩
  intro bal
  simpa [check, scan, Measured.pure] using bal.append_scan [] []

end AlgorithmAnalysis.Delimiters
