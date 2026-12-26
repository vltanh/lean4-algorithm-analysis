module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Segment trees over a monoid

Each node caches the product of its leaves in traversal order.
A query for the half-open interval [i,j) clips to the leaf range.
The counter measures monoid multiplications, including combinations
with the identity when just one child intersects the query.
-/

@[expose] public section
namespace AlgorithmAnalysis.SegmentTree
variable {α : Type} [Monoid α]

inductive Tree (α : Type) where
  | leaf (x : α)
  | branch (l : Tree α) (p : α) (r : Tree α)

inductive Event | combine

open Tree

def read : Tree α → α
  | leaf x => x
  | branch _ p _ => p

def values : Tree α → List α
  | leaf x => [x]
  | branch l _ r => values l ++ values r

def Valid : ℕ → Tree α → Prop
  | 0, leaf _ => True
  | h+1, branch l p r => Valid h l ∧ Valid h r ∧ p = read l * read r
  | _,_ => False

def join (l r : Tree α) : Measured Event (Tree α) := ⟨branch l (read l * read r) r,1⟩

def build (f : ℕ → α) : ℕ → ℕ → Measured Event (Tree α)
  | 0, i => .pure (leaf (f i))
  | h+1,i =>
    (build f h i).bind fun l =>
      (build f h (i + 2^h)).bind fun r => join l r

def set (a : α) : ℕ → Tree α → ℕ → Measured Event (Tree α)
  | 0,t,k => if k = 0 then .pure (leaf a) else .pure t
  | _+1,leaf x,_ => .pure (leaf x)
  | h+1,branch l p r,k =>
    if 2^(h+1) ≤ k then .pure (branch l p r)
    else if k < 2^h then (set a h l k).bind fun u => join u r
    else (set a h r (k-2^h)).bind fun u => join l u

def query : ℕ → Tree α → ℕ → ℕ → Measured Event α
  | 0, t, i, j => .pure (if i = 0 ∧ 0 < j then read t else 1)
  | _+1,leaf x,_,_ => .pure x
  | h+1,branch l p r,i,j =>
    if j ≤ i ∨ 2^(h+1) ≤ i then .pure 1
    else if i = 0 ∧ 2^(h+1) ≤ j then .pure p
    else (query h l i j).bind fun a =>
      (query h r (i-2^h) (j-2^h)).bind fun b => ⟨a*b,1⟩

theorem valid_spec (h : ℕ) (t : Tree α) (ok : Valid h t) :
    (values t).length = 2^h ∧ read t = (values t).prod := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf x => simp [values, read]
    | branch => cases ok
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨vl,vr,eq⟩ := ok
      obtain ⟨lenL,left⟩ := ih l vl
      obtain ⟨lenR,right⟩ := ih r vr
      simp [values, read.eq_2, lenL, lenR, eq, left, right, Nat.pow_succ, Nat.mul_two]

theorem build_spec (f : ℕ → α) (h i : ℕ) :
    let z := build f h i
    Valid h z.value ∧ values z.value = (List.range' i (2^h)).map f ∧ z.cost = 2^h - 1 := by
  induction h generalizing i with
  | zero => simp [build, Measured.pure, values, Valid]
  | succ h ih =>
    obtain ⟨vl,left,costL⟩ := ih i
    obtain ⟨vr,right,costR⟩ := ih (i+2^h)
    simp only [build, Measured.bind, join, Valid, values, left, right, costL, costR]
    refine ⟨⟨vl,vr,trivial⟩,?_,?_⟩
    · rw [← List.map_append, List.range'_append_1, Nat.pow_succ, Nat.mul_two]
    · have := Nat.two_pow_pos h
      rw [Nat.pow_succ]
      omega

theorem set_spec (h : ℕ) (t : Tree α) (ok : Valid h t) (a : α) (k : ℕ) :
    let z := set a h t k
    Valid h z.value ∧ values z.value = (values t).set k a ∧
      z.cost = if k < 2^h then h else 0 := by
  induction h generalizing t k with
  | zero =>
    cases t with
    | branch => cases ok
    | leaf x => cases k <;> simp [set, Measured.pure, Valid, values]
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      have len := (valid_spec _ _ ok).1
      have ⟨vl,vr,_⟩ := ok
      have lenL := (valid_spec _ _ vl).1
      rw [set]
      split
      next out =>
        have outside : (values (branch l p r)).length ≤ k := len.trans_le out
        simp [Measured.pure, ok, List.set_eq_of_length_le outside, out]
      next inside =>
        have lt := Nat.lt_of_not_ge inside
        rw [ite_eq_left lt]
        split
        next low =>
          obtain ⟨v,seq,cost⟩ := ih _ vl k
          simp only [Measured.bind, join, values, Valid, seq, cost, ite_eq_left low]
          rw [List.set_append_left k a (low.trans_eq lenL.symm)]
          exact ⟨⟨v,vr,trivial⟩,rfl,trivial⟩
        next high =>
          obtain ⟨v,seq,cost⟩ := ih _ vr (k-2^h)
          have small : k - 2^h < 2^h := by rw [Nat.pow_succ] at lt; omega
          simp only [Measured.bind, join, values, Valid, seq, cost, ite_eq_left small]
          rw [List.set_append_right k a (lenL.trans_le (Nat.le_of_not_gt high)), lenL]
          exact ⟨⟨vl,v,trivial⟩,rfl,trivial⟩

omit [Monoid α] in
private theorem slice_append (xs ys : List α) (i j : ℕ) :
    ((xs ++ ys).take j).drop i =
      (xs.take j).drop i ++ (ys.take (j-xs.length)).drop (i-xs.length) := by
  rw [List.take_append,List.drop_append]
  by_cases h : xs.length ≤ j
  · rw [show (xs.take j).length = xs.length by rw [List.length_take]; omega]
  · rw [show j-xs.length = 0 by omega]; simp

theorem query_value (h : ℕ) (t : Tree α) (ok : Valid h t) (i j : ℕ) :
    (query h t i j).value = (((values t).take j).drop i).prod := by
  induction h generalizing t i j with
  | zero =>
    cases t with
    | branch => cases ok
    | leaf x =>
      cases i <;> cases j <;> simp [query, values, read, Measured.pure]
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨len,prod⟩ := valid_spec _ _ ok
      obtain ⟨vl,vr,_⟩ := ok
      have left := (valid_spec _ _ vl).1
      rw [query]
      split
      next empty =>
        rw [List.drop_eq_nil_of_le (by rw [List.length_take,len]; omega)]
        rfl
      split
      next full =>
        rw [List.take_of_length_le (len.trans_le full.2),full.1,List.drop_zero]
        exact prod
      simp only [Measured.bind, ih _ vl, ih _ vr, values.eq_2, slice_append,
        List.prod_append, left]

theorem query_free (h : ℕ) (t : Tree α) (i j : ℕ)
    (trivialRange : j ≤ i ∨ 2^h ≤ i ∨ (i = 0 ∧ 2^h ≤ j)) :
    (query h t i j).cost = 0 := by
  cases h with
  | zero => rfl
  | succ h =>
    cases t with
    | leaf => rfl
    | branch l p r =>
      rw [query]
      split
      · rfl
      split
      · rfl
      · omega

/-- Prefixes and suffixes have at most one partially covered child per level. -/
theorem query_cost (h : ℕ) (t : Tree α) (i j : ℕ) :
    (query h t i j).cost ≤ 2*h-1 ∧
      (i = 0 ∨ 2^h ≤ j → (query h t i j).cost ≤ h) := by
  induction h generalizing t i j with
  | zero => simp [query, Measured.pure]
  | succ h ih =>
    cases t with
    | leaf => simp [query, Measured.pure]
    | branch l p r =>
      rw [query]
      split
      · simp [Measured.pure]
      split
      · simp [Measured.pure]
      obtain ⟨left,edgeL⟩ := ih l i j
      obtain ⟨right,edgeR⟩ := ih r (i-2^h) (j-2^h)
      have freeL := query_free h l i j
      have freeR := query_free h r (i-2^h) (j-2^h)
      simp only [Measured.bind, Nat.pow_succ] at *
      omega

theorem query_spec (h : ℕ) (t : Tree α) (ok : Valid h t) (i j : ℕ) :
    let z := query h t i j
    z.value = (((values t).take j).drop i).prod ∧ z.cost ≤ 2*h-1 :=
  ⟨query_value h t ok i j,(query_cost h t i j).1⟩

/-- Omitting only the final leaf makes a prefix query descend every level. -/
theorem prefix_sharp (h : ℕ) (t : Tree α) (ok : Valid h t) :
    (query h t 0 (2^h - 1)).cost = h := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨_,vr,_⟩ := ok
      have pos := Nat.two_pow_pos h
      rw [query, Nat.pow_succ]
      split
      · omega
      split
      · omega
      have left := query_free h l 0 (2^h * 2 - 1) (by omega)
      have diff : 2^h * 2 - 1 - 2^h = 2^h - 1 := by omega
      simp only [Measured.bind,left,Nat.zero_sub,diff,ih r vr,Nat.zero_add]

/-- Omitting only the first leaf attains the suffix bound even when j exceeds the end. -/
theorem suffix_sharp (h : ℕ) (t : Tree α) (ok : Valid h t) (j : ℕ) (long : 2^h ≤ j) :
    (query h t 1 j).cost = h := by
  induction h generalizing t with
  | zero => rfl
  | succ h ih =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨vl,_,_⟩ := ok
      have pos := Nat.two_pow_pos h
      rw [Nat.pow_succ] at long
      rw [query, Nat.pow_succ]
      split
      · omega
      split
      · omega
      have right := query_free h r (1-2^h) (j-2^h) (by omega)
      simp only [Measured.bind,ih l vl (by omega),right]

theorem query_sharp (h : ℕ) (t : Tree α) (ok : Valid h t) (hh : 2 ≤ h) :
    (query h t 1 (2^h - 1)).cost = 2*h-1 := by
  cases h with
  | zero => omega
  | succ h =>
    cases t with
    | leaf => cases ok
    | branch l p r =>
      obtain ⟨vl,vr,_⟩ := ok
      have pos := Nat.one_lt_two_pow (n := h) (by omega)
      rw [query, Nat.pow_succ]
      split
      · omega
      split
      · omega
      have left := suffix_sharp h l vl (2^h * 2 - 1) (by omega)
      have diff : 2^h * 2 - 1 - 2^h = 2^h - 1 := by omega
      simp only [Measured.bind,left,show 1-2^h = 0 by omega,diff,prefix_sharp h r vr]
      omega

/-- An interval within the leaf range attains the multiplication bound at every height. -/
theorem query_worst (h : ℕ) (t : Tree α) (ok : Valid h t) :
    (∀ i j, (query h t i j).cost ≤ 2*h-1) ∧
    ∃ i j, i ≤ j ∧ j ≤ 2^h ∧ (query h t i j).cost = 2*h-1 := by
  refine ⟨fun i j => (query_cost h t i j).1,?_⟩
  by_cases hh : 2 ≤ h
  · have := Nat.one_lt_two_pow (n := h) (by omega)
    exact ⟨1,2^h-1,by omega,by omega,query_sharp h t ok hh⟩
  exact ⟨0,2^h-1,Nat.zero_le _,Nat.sub_le _ _,by rw [prefix_sharp h t ok]; omega⟩

theorem query_after_set (h : ℕ) (t : Tree α) (ok : Valid h t) (a : α) (k i j : ℕ) :
    let z := (set a h t k).bind fun u => query h u i j
    z.value = ((((values t).set k a).take j).drop i).prod ∧
    z.cost ≤ (if k < 2^h then h else 0) + (2*h-1) := by
  obtain ⟨valid,seq,cost⟩ := set_spec h t ok a k
  obtain ⟨eq,bound⟩ := query_spec h _ valid i j
  rw [seq] at eq
  exact ⟨eq,by simp only [Measured.bind,cost]; exact Nat.add_le_add_left bound _⟩

end AlgorithmAnalysis.SegmentTree
