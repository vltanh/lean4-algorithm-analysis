module
public import AlgorithmAnalysis.DataStructures.SegmentTree

/-! Versioned range products. The allocation model charges one constructor
on the copied path and retains a reference to the other subtree. -/

@[expose] public section
namespace AlgorithmAnalysis.SegmentTree
open Tree
variable {α : Type} [Monoid α]

inductive PathCopy : Tree α → Tree α → ℕ → Prop
  | leaf (a b : α) : PathCopy (.leaf a) (.leaf b) 1
  | left {l u : Tree α} {n} (p : α) (r : Tree α) (h : PathCopy l u n) :
    PathCopy (.branch l p r) (.branch u (read u * read r) r) (n+1)
  | right {r u : Tree α} {n} (p : α) (l : Tree α) (h : PathCopy r u n) :
    PathCopy (.branch l p r) (.branch l (read l * read u) u) (n+1)

theorem path_copy (h : ℕ) (t : Tree α) (ok : Valid h t) (a : α) (k : ℕ) (hk : k < 2^h) :
    PathCopy t (set a h t k).value (h+1) := by
  induction h generalizing t k with
  | zero =>
    cases t with
    | branch => cases ok
    | leaf x =>
      simp at hk
      simp [set, hk, Measured.pure]
      exact .leaf x a
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨vl, vr, _⟩ := ok
      rw [set, ite_eq_right (Nat.not_le.mpr hk)]
      split
      · exact .left p r (ih l vl k (by assumption))
      · rw [pow_succ] at hk
        exact .right p l (ih r vr (k-2^h) (by omega))

theorem versions (h : ℕ) (t : Tree α) (ok : Valid h t) (a : α) (k i j : ℕ)
    (hk : k < 2^h) :
    let u := (set a h t k).value
    PathCopy t u (h+1) ∧ Valid h u ∧
    (query h t i j).value = (((values t).take j).drop i).prod ∧
    (query h u i j).value = ((((values t).set k a).take j).drop i).prod ∧
    (query h t i j).cost + (query h u i j).cost ≤ 2 * (2*h-1) := by
  obtain ⟨v,w,_⟩ := set_spec h t ok a k
  obtain ⟨x,y⟩ := query_spec h t ok i j
  obtain ⟨x',y'⟩ := query_spec h _ v i j
  rw [w] at x'
  exact ⟨path_copy h t ok a k hk, v, x, x', by omega⟩

end AlgorithmAnalysis.SegmentTree
