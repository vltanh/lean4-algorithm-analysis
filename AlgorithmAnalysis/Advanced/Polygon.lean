module
public import AlgorithmAnalysis.Advanced.Smawk
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

/-! Maximum perimeter in cyclic vertex order. A geometric input
witnesses the intersection of the diagonals of each quadrilateral.
The DP also applies to any weight matrix with the resulting inequality. -/
@[expose] public noncomputable section
namespace AlgorithmAnalysis.Polygon
open Smawk
abbrev Weights := ℕ → ℕ → ℝ

def Cross (D : Weights) (n : ℕ) :=
  ∀ x y i j, x < y → y < i → i < j → j < n →
    D x j + D y i ≤ D x i + D y j

theorem quadrangle {X : Type} [PseudoMetricSpace X] (v : ℕ → X) (n : ℕ)
    (convex : ∀ x y i j, x < y → y < i → i < j → j < n →
      ∃ p, dist (v x) (v i) = dist (v x) p + dist p (v i) ∧
        dist (v y) (v j) = dist (v y) p + dist p (v j)) :
    Cross (fun i j => dist (v i) (v j)) n := by
  intro x y i j h g l a
  obtain ⟨p,b,c⟩ := convex x y i j h g l a
  dsimp only
  linarith [dist_triangle (v x) p (v j),dist_triangle (v y) p (v i)]

variable {n s k : ℕ} {D : Weights}
def entry (D : Weights) (b : ℕ) (f : ℕ → ℝ) (i x : ℕ) : WithTop ℝ :=
  if b ≤ x ∧ x < i then ↑(-(f x + D x i)) else ⊤

theorem monotone (h : Cross D n) (b : ℕ) (f : ℕ → ℝ) :
    Total (entry D b f) n (Finset.range n) := by
  intro i j u v x _ y _ a m
  by_cases e : i=j
  · rwa [←e]
  have r : b ≤ y ∧ y < i := by
    by_contra z
    simp [entry,z] at m
  by_cases l : b ≤ x
  · have q := h x y i j a r.2 (by omega) v
    simp only [entry,r.1,r.2,l,show x<i by omega,show x<j by omega,show y<j by omega,
      and_self, ↓reduceIte,WithTop.coe_lt_coe] at m ⊢
    linarith
  · simp only [entry,l,r.1,show y<j by omega,true_and,false_and, ↓reduceIte,WithTop.coe_lt_top]

/-- A chain with k interior vertices. Add the closing edge to obtain a (k+2)-gon. -/
inductive Path (D : Weights) (s : ℕ) : ℕ → ℕ → ℝ → Prop
  | edge {i} (h : s < i) : Path D s 0 i (D s i)
  | more {k x d i} (a : Path D s k x d) (l : x < i) :
      Path D s (k+1) i (d+D x i)

theorem span {i d} (p : Path D s k i d) : s+k < i := by
  induction p <;> omega

def stage (D : Weights) (n s : ℕ) : ℕ → (ℕ → ℝ) × ℕ
  | 0 => (D s,0)
  | k+1 =>
    let a := stage D n s k
    let z := solve (entry D (s+k+1) a.1) n (Finset.range n)
    (fun i => a.1 (z.1 i) + D (z.1 i) i,a.2+z.2)

theorem step (h : Cross D n) (k : ℕ) (f : ℕ → ℝ) (i : ℕ) (u : s+k+1 < i) (v : i < n) :
    let x := (solve (entry D (s+k+1) f) n (Finset.range n)).1 i
    s+k < x ∧ x < i ∧ ∀ y, s+k < y → y < i → f y + D y i ≤ f x + D x i := by
  have p := (linear (monotone h (s+k+1) f) ⟨0,Finset.mem_range.mpr (by omega)⟩).1 i v
  set x := (solve (entry D (s+k+1) f) n (Finset.range n)).1 i
  have l : s+k+1 ≤ x ∧ x < i := by
    by_contra z
    have a := p.2 (s+k+1) (Finset.mem_range.mpr (by omega))
    have b := (Prod.Lex.le_iff'.mp a).1
    simp [key,entry,z,u] at b
  refine ⟨l.1,l.2,fun y a b => ?_⟩
  have w := (Prod.Lex.le_iff'.mp (p.2 y (Finset.mem_range.mpr (by omega)))).1
  change entry D (s+k+1) f i x ≤ entry D (s+k+1) f i y at w
  simpa only [entry,l.1,l.2,show s+k+1 ≤ y by omega,b,and_self, ↓reduceIte,WithTop.coe_le_coe,neg_le_neg_iff] using w

theorem optimal (h : Cross D n) (s k i : ℕ) (u : s+k < i) (v : i < n) :
    let a := stage D n s k
    Path D s k i (a.1 i) ∧ ∀ d, Path D s k i d → d ≤ a.1 i := by
  induction k generalizing i with
  | zero =>
    refine ⟨.edge (by omega),fun d p => ?_⟩
    cases p; exact le_rfl
  | succ k ih =>
    obtain ⟨a,b,c⟩ := step h k (stage D n s k).1 i u v
    refine ⟨.more (ih _ a (b.trans v)).1 b,fun d p => ?_⟩
    cases p with
    | @more _ x w _ path l =>
      exact (add_le_add_left ((ih x (span path) (l.trans v)).2 w path) _).trans
        (c x (span path) l)

theorem budget (h : Cross D n) (p : 0 < n) (s k : ℕ) : (stage D n s k).2 ≤ 11*n*k := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    have a := (linear (monotone h (s+k+1) (stage D n s k).1)
      ⟨0,Finset.mem_range.mpr p⟩).2
    rw [Finset.card_range] at a
    rw [stage,Nat.mul_succ]
    dsimp only
    omega

def pairs (n k : ℕ) := (Finset.range n ×ˢ Finset.range n).filter
  (fun z : ℕ × ℕ => z.1+k < z.2)

def score (D : Weights) (n k : ℕ) (z : ℕ × ℕ) :=
  (stage D n z.1 k).1 z.2 + D z.2 z.1

def perimeter (D : Weights) (n k : ℕ) :=
  score D n k (((pairs n k).toList.argmax (score D n k)).getD (0,0))

def PolygonWeight (D : Weights) (n k : ℕ) (w : ℝ) :=
  ∃ s i d, i < n ∧ Path D s k i d ∧ w = d + D i s

theorem maximum (h : Cross D n) (p : k+2 ≤ n) :
    PolygonWeight D n k (perimeter D n k) ∧
    ∀ w, PolygonWeight D n k w → w ≤ perimeter D n k := by
  unfold perimeter
  cases e : (pairs n k).toList.argmax (score D n k) with
  | none =>
    have z : (0,k+1) ∈ (pairs n k).toList := by simp [pairs]; omega
    simp [List.argmax_eq_none.mp e] at z
  | some t =>
    obtain ⟨a,b,_⟩ := List.argmax_eq_some_iff.mp e
    simp only [Finset.mem_toList,pairs,Finset.mem_filter,Finset.mem_product,
      Finset.mem_range] at a
    refine ⟨⟨t.1,t.2,_,a.1.2,(optimal h _ _ _ a.2 a.1.2).1,rfl⟩,?_⟩
    rintro _ ⟨s,i,d,l,q,rfl⟩
    have u := span q
    have v : (s,i) ∈ (pairs n k).toList := by simp [pairs]; omega
    exact (add_le_add_left ((optimal h s k i u l).2 d q) _).trans (b _ v)

def tests (D : Weights) (n k : ℕ) :=
  (∑ j ∈ Finset.range n, (stage D n j k).2) + (pairs n k).card

theorem all_starts (h : Cross D n) (p : 0 < n) (k : ℕ) :
    tests D n k ≤ (11*k+1)*n^2 := by
  have b := Finset.sum_le_sum (s:=Finset.range n) (fun j _ => budget h p j k)
  have t := Finset.card_le_card (Finset.filter_subset
    (fun z : ℕ × ℕ => z.1+k < z.2) (Finset.range n ×ˢ Finset.range n))
  simp only [Finset.card_product,Finset.card_range,Finset.sum_const,smul_eq_mul] at b t
  unfold tests pairs
  exact (Nat.add_le_add b t).trans_eq (by ring)

end AlgorithmAnalysis.Polygon
