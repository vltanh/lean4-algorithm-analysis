module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Basic

/-!
# Run-length coding

Each run stores its symbol and a positive length. Consecutive runs carry
different symbols. The round trips distinguish arbitrary strings from
canonical streams. Charges count symbol tests and output symbols separately.
-/

@[expose] public section
namespace AlgorithmAnalysis.RunLength
open Measured
variable {α : Type}

abbrev Runs (α : Type) := List (α × Nat)
inductive Comparison where | symbol
inductive Output where | symbol

def Fresh (x : α) : Runs α → Prop
  | [] => True
  | (y,_) :: _ => x ≠ y

inductive Canonical : Runs α → Prop
  | nil : Canonical []
  | cons {x : α} {n : Nat} {rs : Runs α} (fresh : Fresh x rs) (tail : Canonical rs) :
      Canonical ((x,n+1) :: rs)

def decode : Runs α → Measured Output (List α)
  | [] => Measured.pure []
  | (x,n) :: rs => (pay Output n).bind fun _ =>
    (decode rs).map (List.replicate n x ++ ·)

theorem decode_spec (rs : Runs α) :
    (decode rs).cost = (rs.map Prod.snd).sum ∧ (decode rs).cost = (decode rs).value.length := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨x,n⟩ := r
    simp [decode, Measured.bind, pay, Measured.map, ih.1, ← ih.2]

variable [DecidableEq α]

def push (x : α) : Runs α → Measured Comparison (Runs α)
  | [] => Measured.pure [(x,1)]
  | (y,n) :: rs => tick Comparison
    (if x = y then (x,n+1) :: rs else (x,1) :: (y,n) :: rs)

def encode : List α → Measured Comparison (Runs α)
  | [] => Measured.pure []
  | x :: xs => (encode xs).bind (push x)

theorem push_spec (x : α) (rs : Runs α) (ok : Canonical rs) :
    Canonical (push x rs).value ∧
    (decode (push x rs).value).value = x :: (decode rs).value ∧
    (push x rs).value.length ≤ rs.length + 1 ∧ (push x rs).value ≠ [] ∧
    (push x rs).cost = if rs.isEmpty then 0 else 1 := by
  cases ok with
  | nil => exact ⟨.cons trivial .nil, rfl, Nat.le_refl _, by simp [push, Measured.pure], rfl⟩
  | @cons y n rs fresh tail =>
    by_cases h : x = y
    · subst y
      refine ⟨by simpa [push, tick] using (Canonical.cons (n := n+1) fresh tail), ?_⟩
      simp [push, tick, decode, pay, Measured.bind, Measured.map, List.replicate_succ]
    · have f : Fresh x ((y,n+1) :: rs) := h
      refine ⟨by simpa [push, tick, h] using (Canonical.cons (n := 0) f (.cons fresh tail)), ?_⟩
      simp [push, tick, h, decode, pay, Measured.bind, Measured.map]

theorem encode_spec (xs : List α) :
    Canonical (encode xs).value ∧ (decode (encode xs).value).value = xs ∧
    (encode xs).value.length ≤ xs.length ∧ (encode xs).cost = xs.length - 1 := by
  induction xs with
  | nil => exact ⟨.nil, rfl, Nat.le_refl _, rfl⟩
  | cons x xs ih =>
    obtain ⟨ok,dec,len,c⟩ := ih
    obtain ⟨good,eq,size,_,t⟩ := push_spec x _ ok
    refine ⟨good, eq.trans (congrArg (x :: ·) dec), Nat.le_trans size (Nat.succ_le_succ len), ?_⟩
    simp only [encode, Measured.bind, List.length_cons, c, t]
    split
    · rename_i h
      rw [List.isEmpty_iff.mp h] at dec
      change [] = xs at dec
      simp [← dec]
    · rename_i h
      have : xs ≠ [] := by
        intro e
        subst xs
        exact h rfl
      have := List.length_pos_of_ne_nil this
      omega

theorem encode_run (x : α) (n : Nat) (xs : List α) (fresh : Fresh x (encode xs).value) :
    (encode (List.replicate (n+1) x ++ xs)).value = (x,n+1) :: (encode xs).value := by
  induction n with
  | zero =>
    change (push x (encode xs).value).value = _
    cases e : (encode xs).value with
    | nil => rfl
    | cons pair rs =>
      obtain ⟨y,k⟩ := pair
      rw [e] at fresh
      simp [push, tick, show x ≠ y from fresh]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, encode, Measured.bind]
    simp [ih, push, tick]

theorem Canonical.roundtrip {rs : Runs α} (ok : Canonical rs) :
    (encode (decode rs).value).value = rs := by
  induction ok with
  | nil => rfl
  | @cons x n tail f _ ih =>
    change (encode (List.replicate (n+1) x ++ (decode tail).value)).value = _
    rw [encode_run _ _ _ (by rw [ih]; exact f), ih]

theorem Canonical.unique {a b : Runs α} (ha : Canonical a) (hb : Canonical b)
    (h : (decode a).value = (decode b).value) : a = b := by
  exact ha.roundtrip.symm.trans ((congrArg (fun xs => (encode xs).value) h).trans hb.roundtrip)

end AlgorithmAnalysis.RunLength
