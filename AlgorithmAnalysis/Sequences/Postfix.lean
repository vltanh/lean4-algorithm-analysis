module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic

/-!
# A postfix evaluator for binary operations

A program is valid precisely when it encodes a single expression tree.
A binary operation pops the right operand first. The proof tracks this
order without imposing any algebraic laws on the operations.
-/

@[expose] public section
namespace AlgorithmAnalysis.Postfix
open Measured
variable {α σ : Type}

inductive Expr (α σ : Type) where
  | leaf (x : α)
  | fork (op : σ) (left right : Expr α σ)
  deriving Repr

inductive Token (α σ : Type) where
  | push (x : α)
  | apply (op : σ)
  deriving Repr

inductive Read where | token

def code : Expr α σ → List (Token α σ)
  | .leaf x => [.push x]
  | .fork op l r => code l ++ code r ++ [.apply op]

variable (act : σ → α → α → α)

def value : Expr α σ → α
  | .leaf x => x
  | .fork op l r => act op (value l) (value r)

def run (stack : List α) : List (Token α σ) → Measured Read (Option α)
  | [] => Measured.pure (match stack with | [x] => some x | _ => none)
  | .push x :: xs => (pay Read 1).bind fun _ => run (x :: stack) xs
  | .apply op :: xs => (pay Read 1).bind fun _ =>
    match stack with
    | y :: x :: rest => run (act op x y :: rest) xs
    | _ => Measured.pure none

def eval (xs : List (Token α σ)) := run act [] xs

theorem run_code (e : Expr α σ) (stack : List α) (xs : List (Token α σ)) :
    (run act stack (code e ++ xs)).value = (run act (value act e :: stack) xs).value := by
  induction e generalizing stack xs with
  | leaf => rfl
  | fork op l r hl hr => simp [code, value, hl, hr, run, Measured.bind]

theorem run_sound (stack : List (Expr α σ)) (xs : List (Token α σ)) (v : α)
    (h : (run act (stack.map (value act)) xs).value = some v) :
    ∃ e, code e = stack.reverse.flatMap code ++ xs ∧ value act e = v := by
  induction xs generalizing stack with
  | nil =>
    match stack with
    | [] => simp [run, Measured.pure] at h
    | [e] => exact ⟨e, by simp, Option.some.inj h⟩
    | _ :: _ :: _ => simp [run, Measured.pure] at h
  | cons t xs ih =>
    cases t with
    | push x =>
      obtain ⟨e,eq,out⟩ := ih (.leaf x :: stack) h
      exact ⟨e, by simpa [code] using eq, out⟩
    | apply op =>
      match stack with
      | [] => simp [run, Measured.bind, Measured.pure] at h
      | [_] => simp [run, Measured.bind, Measured.pure] at h
      | y :: x :: rest =>
        obtain ⟨e,eq,out⟩ := ih (.fork op x y :: rest) h
        exact ⟨e, by simpa [code] using eq, out⟩

theorem run_cost (stack : List α) (xs : List (Token α σ)) :
    (run act stack xs).cost ≤ xs.length ∧
    ((run act stack xs).value ≠ none → (run act stack xs).cost = xs.length) := by
  induction xs generalizing stack with
  | nil => simp [run, Measured.pure]
  | cons t xs ih =>
    have step (s : List α) :
        1 + (run act s xs).cost ≤ xs.length + 1 ∧
        ((run act s xs).value ≠ none → 1 + (run act s xs).cost = xs.length + 1) :=
      ⟨by have := (ih s).1; omega, fun h => by rw [(ih s).2 h, Nat.add_comm]⟩
    cases t with
    | push x => exact step (x :: stack)
    | apply op =>
      match stack with
      | [] => simp [run, Measured.bind, Measured.pure, pay]
      | [_] => simp [run, Measured.bind, Measured.pure, pay]
      | y :: x :: xs => exact step (act op x y :: xs)

theorem eval_spec (xs : List (Token α σ)) :
    (∀ v, (eval act xs).value = some v ↔ ∃ e, code e = xs ∧ value act e = v) ∧
    (eval act xs).cost ≤ xs.length ∧
    ((eval act xs).value ≠ none → (eval act xs).cost = xs.length) := by
  refine ⟨fun v => ⟨run_sound act [] xs v, ?_⟩, run_cost act [] xs⟩
  rintro ⟨e,rfl,rfl⟩
  simpa [eval, run, Measured.pure] using run_code act e [] []

theorem eval_code (e : Expr α σ) :
    (eval act (code e)).value = some (value act e) ∧ (eval act (code e)).cost = (code e).length := by
  have ok := eval_spec act (code e)
  have h := (ok.1 _).mpr ⟨e,rfl,rfl⟩
  exact ⟨h, ok.2.2 (by simp [h])⟩

end AlgorithmAnalysis.Postfix
