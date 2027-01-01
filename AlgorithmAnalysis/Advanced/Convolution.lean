module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Truncated coefficient products, wildcard correlations, and rolling
polynomial fingerprints. No asymptotic FFT backend is assumed. -/

@[expose] public section
namespace AlgorithmAnalysis
open Finset
namespace SumProduct

def reaches (xs : List ℕ) (i : ℕ) := ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = i

def represents (xs : List ℕ) (t : ℕ) (p : ℕ → ℕ) :=
  ∀ i ≤ t, 0 < p i ↔ reaches xs i

def coeff (p q : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range (i+1), p j * q (i-j)

def trim (t : ℕ) (p q : ℕ → ℕ) (i : ℕ) := if i ≤ t then coeff p q i else 0

theorem merge {xs ys : List ℕ} {p q : ℕ → ℕ} {t : ℕ}
    (a : represents xs t p) (b : represents ys t q) : represents (xs ++ ys) t (trim t p q) := by
  intro i hi
  rw [trim,ite_eq_left hi,coeff,sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨j,hj,pos⟩
    rw [mem_range] at hj
    have l : 0 < p j := Nat.pos_of_mul_pos_right pos
    have r : 0 < q (i-j) := Nat.pos_of_mul_pos_left pos
    obtain ⟨u,h,e⟩ := (a j (by omega)).mp l
    obtain ⟨v,k,f⟩ := (b (i-j) (by omega)).mp r
    exact ⟨_,h.append k,by rw [List.sum_append,e,f]; omega⟩
  · rintro ⟨l,h,rfl⟩
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
    rw [List.sum_append] at *
    refine ⟨u.sum,mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_pos ((a _ (by omega)).mpr ⟨u,hu,rfl⟩) ((b _ (by omega)).mpr ⟨v,hv,rfl⟩)

end SumProduct

namespace Wildcard

/-- Encode a wildcard by zero on either side. -/
def corr (x y : ℕ → ℕ) (m offset a b : ℕ) : ℤ :=
  ∑ i ∈ range m, (x i : ℤ)^a * (y (offset+i) : ℤ)^b

def score (x y : ℕ → ℕ) (m offset : ℕ) :=
  corr x y m offset 3 1 + corr x y m offset 1 3 - 2 * corr x y m offset 2 2

theorem match_iff (x y : ℕ → ℕ) (m offset : ℕ) :
    score x y m offset = 0 ↔
    ∀ i < m, x i = 0 ∨ y (offset+i) = 0 ∨ x i = y (offset+i) := by
  let f := fun i => (x i : ℤ) * y (offset+i) * ((x i : ℤ) - y (offset+i))^2
  have e : score x y m offset = ∑ i ∈ range m, f i := by
    simp only [score,corr,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold f; ring
  have pos (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  rw [e,sum_eq_zero_iff_of_nonneg (fun i _ => pos i)]
  simp [f,mul_eq_zero,sub_eq_zero,or_assoc]

end Wildcard

namespace Rolling
variable {R : Type} [CommRing R] (b : R)

def hash : List R → R
  | [] => 0
  | x::xs => x*b^xs.length + hash xs

theorem append (xs : List R) (z : R) : hash b (xs ++ [z]) = b * hash b xs + z := by
  induction xs with
  | nil => simp [hash]
  | cons x xs ih =>
    simp only [List.cons_append,hash,ih,List.length_append,List.length_singleton,pow_succ]
    ring

def roll (weight old first last : R) := b * (old - first * weight) + last

theorem update (x z : R) (xs : List R) :
    roll b (b^xs.length) (hash b (x::xs)) x z = hash b (xs ++ [z]) := by
  rw [append,roll,hash]
  ring

variable [DecidableEq R]

def comparisons : List R → List R → ℕ
  | x::xs,y::ys => 1 + if x = y then comparisons xs ys else 0
  | _,_ => 0

omit [CommRing R] in
theorem same (xs : List R) : comparisons xs xs = xs.length := by
  induction xs <;> simp_all [comparisons,add_comm]

/-- Charge verification separately from the fingerprint computation. -/
def work (p text : List R) :=
  ∑ i ∈ range (text.length+1-p.length),
    let w := (text.drop i).take p.length
    if hash b w = hash b p then comparisons p w else 0

theorem worst (p text : List R) :
    work b p text ≤ (text.length+1-p.length)*p.length := by
  have le (xs ys : List R) : comparisons xs ys ≤ xs.length := by
    induction xs generalizing ys with
    | nil => simp [comparisons]
    | cons x xs ih =>
      cases ys with
      | nil => simp [comparisons]
      | cons y ys => simp [comparisons]; split <;> have := ih ys <;> omega
  unfold work
  simpa using sum_le_sum (s := range (text.length+1-p.length))
    (f := fun i => let w := (text.drop i).take p.length
                   if hash b w = hash b p then comparisons p w else 0)
    (g := fun _ => p.length) (fun i _ => by dsimp; split; exact le _ _; omega)

theorem sharp (x : R) (m n : ℕ) :
    work b (List.replicate m x) (List.replicate n x) = (n+1-m)*m := by
  unfold work
  simp only [List.length_replicate]
  rw [sum_const_nat (m := m),card_range]
  intro i h
  rw [mem_range] at h
  simp [List.drop_replicate,List.take_replicate,min_eq_left (show m ≤ n-i by omega),same]

end Rolling
end AlgorithmAnalysis
