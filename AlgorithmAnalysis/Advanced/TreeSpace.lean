module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Static size certificates. Compact suffix trees store endpoints
on edges. Red-black trees use internal nodes as the size measure. -/

@[expose] public section
namespace AlgorithmAnalysis
namespace SuffixSpace
open Finset

/-- Each branch has at least two children. An edge label is the
half-open interval between its two endpoints in the original text. -/
inductive Tree where
  | leaf (start : ℕ)
  | node (m : ℕ) (branch : 2 ≤ m) (labels : Fin m → ℕ × ℕ) (children : Fin m → Tree)

def nodes : Tree → ℕ
  | .leaf _ => 1
  | .node _ _ _ c => 1 + ∑ i, nodes (c i)

def leaves : Tree → ℕ
  | .leaf _ => 1
  | .node _ _ _ c => ∑ i, leaves (c i)

theorem compact (t : Tree) : nodes t + 1 ≤ 2 * leaves t := by
  induction t with
  | leaf => exact le_rfl
  | node m branch labels c ih =>
    have b := sum_le_sum (s := univ) fun i _ => ih i
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin] at b
    simp at b
    rw [nodes,leaves]
    omega

def explicitChars (n : ℕ) := ∑ i ∈ range n, (n-i)

theorem storage (n : ℕ) (t : Tree) (onePerSuffix : leaves t = n) :
    nodes t ≤ 2*n-1 ∧ 2 * explicitChars n = n * (n+1) := by
  have b := compact t
  refine ⟨by omega,?_⟩
  clear t onePerSuffix b
  induction n with
  | zero => simp [explicitChars]
  | succ n ih =>
    unfold explicitChars at *
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,mul_add,ih]
    ring

end SuffixSpace
namespace RedBlackHeight

inductive Tree
  | empty
  | node (red : Bool) (l r : Tree)

def size : Tree → ℕ
  | .empty => 0
  | .node _ l r => size l + size r + 1

def height : Tree → ℕ
  | .empty => 0
  | .node _ l r => max (height l) (height r) + 1

/-- The flag permits a red root. The index counts black internal nodes
on every path to an external leaf. -/
inductive Valid : Bool → ℕ → Tree → Prop
  | empty (b) : Valid b 0 .empty
  | red {k l r} (a : Valid false k l) (b : Valid false k r) : Valid true k (.node true l r)
  | black {k l r} (flag) (a : Valid true k l) (b : Valid true k r) :
    Valid flag (k+1) (.node false l r)

theorem bounds {b k t} (h : Valid b k t) :
    2^k ≤ size t+1 ∧ height t ≤ 2*k+b.toNat := by
  induction h with
  | empty => simp [size,height]
  | red _ _ a b => simp [height,size] at *; omega
  | black _ _ _ a b => simp [height,size,pow_succ] at *; omega

theorem logarithmic {k t} (h : Valid false k t) :
    height t ≤ 2 * Nat.log 2 (size t+1) := by
  obtain ⟨a,b⟩ := bounds h
  have := Nat.le_log_of_pow_le (by decide) a
  simp at b
  omega

end RedBlackHeight
end AlgorithmAnalysis
