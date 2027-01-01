module
public import AlgorithmAnalysis.Core.Eliminate
public import AlgorithmAnalysis.DataStructures.SearchTree

/-!
# Height, diameter and balance of binary trees

A node is identified by the sequence of left and right choices from the
root. Repeated labels are allowed. Height counts nodes on a longest
root path. Diameter counts edges between two occupied positions.
-/

@[expose] public section
namespace AlgorithmAnalysis.TreeMetrics
open SearchTree SearchTree.Tree Measured
variable {α : Type}

/-- `false` follows the left child and `true` follows the right child. -/
def occupied : Tree α → List Bool → Prop
  | .empty, _ => False
  | .node .., [] => True
  | .node l _ _, false :: p => occupied l p
  | .node _ _ r, true :: p => occupied r p

/-- Follow both paths to their last common node, then count the edges on each side. -/
def distance : List Bool → List Bool → ℕ
  | [], q => q.length
  | p, [] => p.length
  | x :: p, y :: q => if x == y then distance p q else p.length + q.length + 2

def Balanced : Tree α → Prop
  | .empty => True
  | .node l _ r => Balanced l ∧ Balanced r ∧
      height l ≤ height r + 1 ∧ height r ≤ height l + 1

structure Summary where
  depth : ℕ
  span : ℕ
  balanced : Bool
  deriving Repr

/-- Combine the two child summaries when leaving each node in postorder. -/
def measure : Tree α → Measured Visit Summary
  | .empty => Measured.pure ⟨0,0,true⟩
  | .node l _ r => (measure l).bind fun a => (measure r).bind fun b =>
      tick Visit ⟨max a.depth b.depth + 1,
        max (a.depth + b.depth) (max a.span b.span),
        a.balanced && b.balanced && decide (a.depth ≤ b.depth + 1) &&
          decide (b.depth ≤ a.depth + 1)⟩

theorem measure_spec (t : Tree α) :
    (measure t).cost = (values t).length ∧ (measure t).value.depth = height t ∧
    ((measure t).value.balanced = true ↔ Balanced t) := by
  induction t with
  | empty => simp [measure, Measured.pure, values, height, Balanced]
  | node l x r hl hr =>
    simp [measure, Measured.bind, Measured.tick, values, height, Balanced,
      hl.1, hr.1, hl.2.1, hr.2.1, hl.2.2, hr.2.2, and_assoc, Nat.add_comm]

def diameter (t : Tree α) := (measure t).map Summary.span

theorem diameter_node (l r : Tree α) (x : α) :
    (diameter (.node l x r)).value =
      max (height l + height r) (max (diameter l).value (diameter r).value) := by
  simp [diameter, measure, Measured.bind, Measured.map, (measure_spec l).2.1, (measure_spec r).2.1]

theorem height_bound {t : Tree α} {p : List Bool} (h : occupied t p) :
    p.length < height t := by
  induction t generalizing p with
  | empty => contradiction
  | node l x r hl hr =>
    rw [height]
    rcases p with _|⟨_|_,p⟩
    · simp
    · have := hl (p := p) h
      simp only [List.length_cons]
      omega
    · have := hr (p := p) h
      simp only [List.length_cons]
      omega

theorem deepest {t : Tree α} (h : t ≠ .empty) :
    ∃ p, occupied t p ∧ p.length + 1 = height t := by
  induction t with
  | empty => contradiction
  | node l x r hl hr =>
    rw [height]
    by_cases left : height r ≤ height l
    · rw [max_eq_left left]
      by_cases le : l = .empty
      · exact ⟨[], trivial, by simp [le,height]⟩
      obtain ⟨p,ok,hp⟩ := hl le
      exact ⟨false :: p,ok,by simp [hp]⟩
    · rw [max_eq_right (by omega)]
      obtain ⟨p,ok,hp⟩ := hr (by intro e; simp [e,height] at left)
      exact ⟨true :: p,ok,by simp [hp]⟩

theorem upper {t : Tree α} {p q : List Bool} (a : occupied t p) (b : occupied t q) :
    distance p q ≤ (diameter t).value := by
  induction t generalizing p q with
  | empty => contradiction
  | node l x r hl hr =>
    rw [diameter_node]
    have hp := height_bound a
    have hq := height_bound b
    rw [height] at hp hq
    rcases p with _|⟨_|_,p⟩ <;> rcases q with _|⟨_|_,q⟩ <;>
      simp [occupied, distance] at a b hp hq ⊢
    all_goals try exact Or.inr (Or.inl (hl a b))
    all_goals try exact Or.inr (Or.inr (hr a b))
    all_goals try omega
    all_goals have := height_bound a; have := height_bound b; omega

theorem through (l r : Tree α) (x : α) :
    ∃ p q, occupied (.node l x r) p ∧ occupied (.node l x r) q ∧
      distance p q = height l + height r := by
  by_cases le : l = .empty
  · subst l
    by_cases re : r = .empty
    · exact ⟨[],[],trivial,trivial,by simp [height,re,distance]⟩
    obtain ⟨q,ok,hq⟩ := deepest re
    exact ⟨[],true :: q,trivial,ok,by simp [distance,height,hq]⟩
  obtain ⟨p,hp,ep⟩ := deepest le
  by_cases re : r = .empty
  · exact ⟨false :: p,[],hp,trivial,by simp [distance,re,height,ep]⟩
  obtain ⟨q,hq,eq⟩ := deepest re
  exact ⟨false :: p,true :: q,hp,hq,by simp [distance]; omega⟩

theorem attained {t : Tree α} (h : t ≠ .empty) :
    ∃ p q, occupied t p ∧ occupied t q ∧ distance p q = (diameter t).value := by
  induction t with
  | empty => contradiction
  | node l x r hl hr =>
    rw [diameter_node]
    by_cases c : max (diameter l).value (diameter r).value ≤ height l + height r
    · rw [max_eq_left c]
      exact through l r x
    rw [max_eq_right (by omega)]
    by_cases d : (diameter r).value ≤ (diameter l).value
    · rw [max_eq_left d]
      obtain ⟨p,q,hp,hq,eq⟩ := hl (by
        intro e
        have : (diameter l).value = 0 := by rw [e]; rfl
        omega)
      exact ⟨false :: p,false :: q,hp,hq,by simp [distance,eq]⟩
    rw [max_eq_right (by omega)]
    obtain ⟨p,q,hp,hq,eq⟩ := hr (by
      intro e
      have : (diameter r).value = 0 := by rw [e]; rfl
      omega)
    exact ⟨true :: p,true :: q,hp,hq,by simp [distance,eq]⟩

theorem diameter_spec (t : Tree α) :
    (diameter t).cost = (values t).length ∧
    (∀ p q, occupied t p → occupied t q → distance p q ≤ (diameter t).value) ∧
    (t = .empty ∧ (diameter t).value = 0 ∨
      ∃ p q, occupied t p ∧ occupied t q ∧ distance p q = (diameter t).value) := by
  refine ⟨(measure_spec t).1,fun _ _ => upper,?_⟩
  by_cases e : t = .empty
  · exact Or.inl ⟨e,by rw [e]; rfl⟩
  exact Or.inr (attained e)

/-- A separate traversal just for the height. -/
def heightScan : Tree α → Measured Visit ℕ
  | .empty => Measured.pure 0
  | .node l _ r => (heightScan l).bind fun a => (heightScan r).bind fun b =>
      tick Visit (max a b + 1)

theorem heightScan_spec (t : Tree α) :
    (heightScan t).value = height t ∧ (heightScan t).cost = (values t).length := by
  induction t with
  | empty => exact ⟨rfl,rfl⟩
  | node l _ r hl hr =>
    simp [heightScan, Measured.bind, height, values, hl.1, hl.2, hr.1, hr.2, Nat.add_comm]

/-- Recompute the two heights at every node. -/
def rescan : Tree α → Measured Visit ℕ
  | .empty => Measured.pure 0
  | .node l _ r => (rescan l).bind fun a => (rescan r).bind fun b =>
      (heightScan l).bind fun i => (heightScan r).bind fun j =>
        tick Visit (max (i+j) (max a b))

/-- Pairs from opposite child subtrees, grouped at their last common node. -/
def separated : Tree α → ℕ
  | .empty => 0
  | .node l _ r => separated l + separated r + (values l).length * (values r).length

theorem triangular_add (m n : ℕ) :
    triangular (m+n) = triangular m + triangular n + m*n := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    rw [← Nat.add_assoc, triangular_succ, ih, triangular_succ, Nat.mul_succ]
    omega

theorem rescan_exact (t : Tree α) :
    (rescan t).value = (diameter t).value ∧
    (rescan t).cost + separated t = triangular (values t).length := by
  induction t with
  | empty => simp [rescan, diameter, Measured.map, measure, Measured.pure, separated, triangular, values]
  | node l x r hl hr =>
    simp only [rescan, Measured.bind, tick_value, tick_cost, diameter_node,
      (heightScan_spec l).1, (heightScan_spec l).2, (heightScan_spec r).1,
      (heightScan_spec r).2, hl.1, hr.1, separated, values, List.length_append,
      List.length_cons, ← Nat.add_assoc]
    rw [true_and, triangular_succ, triangular_add, ← hl.2, ← hr.2]
    ac_rfl

theorem rescan_bound (t : Tree α) :
    (rescan t).cost ≤ (values t).length * ((values t).length + 1) / 2 :=
  Nat.le.intro (rescan_exact t).2

def spine (x : α) : ℕ → Tree α
  | 0 => .empty
  | n+1 => .node (spine x n) x .empty

theorem rescan_sharp (x : α) (n : ℕ) :
    (values (spine x n)).length = n ∧
    (rescan (spine x n)).cost = n * (n+1) / 2 := by
  have facts : (values (spine x n)).length = n ∧ separated (spine x n) = 0 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [spine, values, separated, ih.1, ih.2]
  exact ⟨facts.1,by simpa [facts.1,facts.2,triangular] using (rescan_exact (spine x n)).2⟩

end AlgorithmAnalysis.TreeMetrics
