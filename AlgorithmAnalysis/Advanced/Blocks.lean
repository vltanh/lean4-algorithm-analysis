module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Search in a leaf-oriented B-tree. One node fits in one block.
Separators route keys to children. Only block reads are charged. -/

@[expose] public section
namespace AlgorithmAnalysis.BlockTree
open Finset
variable {α : Type}

inductive Tree (α : Type)
  | leaf (items : List α)
  | node (m : ℕ) (route : α → Fin m) (children : Fin m → Tree α)

def contains (x : α) : Tree α → Prop
  | .leaf xs => x ∈ xs
  | .node _ _ c => ∃ i, contains x (c i)

def entries : Tree α → ℕ
  | .leaf xs => xs.length
  | .node _ _ c => ∑ i, entries (c i)

def valid (B : ℕ) : Bool → ℕ → Tree α → Prop
  | _,0,.leaf xs => 0 < xs.length ∧ xs.length ≤ 2*B
  | root,h+1,.node m r c =>
    (if root then 2 else B) ≤ m ∧ m ≤ 2*B ∧ (∀ i, valid B false h (c i)) ∧
      ∀ x i, contains x (c i) → r x = i
  | _,_,_ => False

inductive Read

def search [DecidableEq α] (x : α) : Tree α → Measured Read Bool
  | .leaf xs => ⟨decide (x ∈ xs),1⟩
  | .node _ r c => let a := search x (c (r x)); ⟨a.value,a.cost+1⟩

theorem exact [DecidableEq α] (x : α) (B h : ℕ) (t : Tree α) (root : Bool)
    (ok : valid B root h t) :
    ((search x t).value = true ↔ contains x t) ∧ (search x t).cost = h+1 := by
  induction h generalizing t root with
  | zero => cases t <;> simp_all [valid,search,contains]
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | node m r c =>
      obtain ⟨_,_,children,route⟩ := ok
      obtain ⟨v,w⟩ := ih _ _ (children (r x))
      simp only [contains,search,v,w]
      refine ⟨⟨fun q => ⟨_,q⟩,?_⟩,trivial⟩
      rintro ⟨i,p⟩
      rw [route x i p]
      exact p

theorem capacity (B h : ℕ) (t : Tree α) (root : Bool) (ok : valid B root h t) :
    B^(if root then h-1 else h) ≤ entries t := by
  induction h generalizing t root with
  | zero =>
    cases t with
    | leaf xs => simpa [entries] using (show 1 ≤ xs.length from ok.1)
    | node => cases ok
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | node m r c =>
      obtain ⟨fan,_,children,_⟩ := ok
      have e := sum_le_sum (s := univ) fun i _ => ih _ _ (children i)
      simp only [Bool.false_eq_true,ite_false,sum_const,card_univ,Fintype.card_fin] at e
      change m*B^h ≤ ∑ i, entries (c i) at e
      rw [entries]
      apply le_trans _ e
      cases root
      · simp only [Bool.false_eq_true,ite_false,pow_succ'] at *
        exact Nat.mul_le_mul_right _ fan
      · simp only [ite_true,Nat.add_sub_cancel] at *
        exact Nat.le_mul_of_pos_left _ (by omega)

theorem logarithmic [DecidableEq α] (x : α) (B h : ℕ) (t : Tree α) (big : 1 < B)
    (ok : valid B true h t) : (search x t).cost ≤ Nat.log B (entries t)+2 := by
  have b := Nat.le_log_of_pow_le big (capacity B h t true ok)
  simp only [ite_true] at b
  rw [(exact x B h t true ok).2]
  omega

end AlgorithmAnalysis.BlockTree
