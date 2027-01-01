module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

/-! Carry-free vertex cover reduction. One digit records cardinality and
one digit per edge records selected incidences and an optional slack bit. -/

@[expose] public section
namespace AlgorithmAnalysis.CoverSum
open Finset

def pack (b : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, d => d 0 + b * pack b n (fun i => d i.succ)

theorem unique (b n : ℕ) (x y : Fin n → ℕ) (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (eq : pack b n x = pack b n y) : x = y := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [pack] at eq
    have h := congrArg (· % b) eq
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at h
    rw [h] at eq
    have e := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel eq)
    have t := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => hx _) (fun i => hy _) e
    funext i
    exact Fin.cases h (congrFun t) i

theorem additive {α : Type} (b n : ℕ) (s : Finset α) (d : α → Fin n → ℕ) :
    ∑ a ∈ s, pack b n (d a) = pack b n (fun i => ∑ a ∈ s, d a i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, sum_add_distrib, ← mul_sum]
    rw [ih]

variable {n m : ℕ} (g : Fin m → Fin n × Fin n) (k : ℕ)
def base (n k : ℕ) := n + k + 4
def covered (s : Finset (Fin n)) := ∀ i, (g i).1 ∈ s ∨ (g i).2 ∈ s
def bit (s : Finset (Fin n)) (v : Fin n) : ℕ := if v ∈ s then 1 else 0

/-- The first k identical padding items may be used whenever a cover
has fewer than k vertices. A slack item contributes one at its own edge. -/
def digits (s : Finset (Fin n)) (pad : ℕ) (slack : Fin m → Bool) : Fin (m+1) → ℕ :=
  Fin.cons (s.card + pad) (fun i =>
    bit s (g i).1 + bit s (g i).2 + (slack i).toNat)

def target (m k : ℕ) : Fin (m+1) → ℕ := Fin.cons k (fun _ => 2)

theorem reduction :
    (∃ s, covered g s ∧ s.card ≤ k) ↔
    ∃ s pad slack, pad ≤ k ∧ pack (base n k) (m+1) (digits g s pad slack) =
      pack (base n k) (m+1) (target m k) := by
  constructor
  · rintro ⟨s,h,b⟩
    refine ⟨s,k-s.card,fun i => decide (bit s (g i).1 + bit s (g i).2 = 1), by omega,?_⟩
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp [digits,target,Nat.add_sub_of_le b]
    | succ j =>
      have := h j
      by_cases u : (g j).1 ∈ s <;> by_cases v : (g j).2 ∈ s <;>
        simp_all [digits,target,bit]
  · rintro ⟨s,pad,slack,h,e⟩
    have b := card_le_univ s
    rw [Fintype.card_fin] at b
    have eq := unique _ _ _ _ (by
      intro i
      cases i using Fin.cases with
      | zero => simp [digits,base]; omega
      | succ j =>
        cases a : slack j <;> simp [digits,bit,a,base] <;> split_ifs <;> omega)
      (by intro i; cases i using Fin.cases <;> simp [target,base] ; omega) e
    refine ⟨s,?_,?_⟩
    · intro i
      have c := congrFun eq i.succ
      by_cases u : (g i).1 ∈ s
      · exact .inl u
      right
      by_contra v
      cases a : slack i <;> simp [digits,target,bit,a,u,v] at c
    · have c := congrFun eq 0
      simp [digits,target] at c
      omega


def vertex (v : Fin n) : Fin (m+1) → ℕ :=
  Fin.cons 1 fun i => (if (g i).1 = v then 1 else 0) + (if (g i).2 = v then 1 else 0)

def extra (i : Fin m) : Fin (m+1) → ℕ :=
  Fin.cons 0 fun j => if j = i then 1 else 0

def padding (m : ℕ) : Fin (m+1) → ℕ := Fin.cons 1 fun _ => 0

theorem plus (b n : ℕ) (x y : Fin n → ℕ) :
    pack b n x + pack b n y = pack b n (fun i => x i + y i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [add_add_add_comm, ← mul_add, ih]

/-- Each integer can be prepared before the choice of the subset.
In particular, the slack summands do not depend on the selected vertices. -/
theorem subset (s : Finset (Fin n)) (pad : ℕ) (slack : Fin m → Bool) (b : ℕ) :
    (∑ v ∈ s, pack b (m+1) (vertex g v)) +
    (∑ _ ∈ range pad, pack b (m+1) (padding m)) +
    (∑ i ∈ univ.filter (fun i => slack i), pack b (m+1) (extra i)) =
      pack b (m+1) (digits g s pad slack) := by
  rw [additive, additive, additive, plus, plus]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [vertex, padding, extra, digits]
  | succ i =>
    cases h : slack i <;>
      simp [vertex,padding,extra,digits,bit,sum_add_distrib,h]

/-- Rectangular output, including the target and explicit leading zeros. -/
theorem output (n m k : ℕ) :
    Fintype.card ((Fin n ⊕ Fin k ⊕ Fin m ⊕ Unit) × Fin (m+1)) =
      (n+k+m+1)*(m+1) := by
  simp [add_assoc]

end AlgorithmAnalysis.CoverSum
