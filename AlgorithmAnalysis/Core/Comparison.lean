module
public import Mathlib.Order.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise

/-! A common comparison unit and the specification of a sorted permutation. -/

@[expose] public section
namespace AlgorithmAnalysis.Ordering
variable {α : Type} [LinearOrder α]

inductive Compare | key

def Ordered (xs ys : List α) := ys.Perm xs ∧ ys.Pairwise (· ≤ ·)

theorem Ordered.unique {l a b : List α} (ha : Ordered l a) (hb : Ordered l b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ha.2 hb.2 (ha.1.trans hb.1.symm)

theorem Ordered.cons {l t : List α} {x : α} (h : Ordered l t) (first : ∀ y ∈ l, x ≤ y) :
    Ordered (x :: l) (x :: t) :=
  ⟨h.1.cons _, List.pairwise_cons.mpr ⟨fun _ hy => first _ (h.1.subset hy), h.2⟩⟩

theorem Ordered.perm {l r t : List α} (h : Ordered l t) (p : l.Perm r) : Ordered r t :=
  ⟨h.1.trans p, h.2⟩

end AlgorithmAnalysis.Ordering
