module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Pairwise

/-!
# Binary search trees and rebuilding at minimum height

Each visit counts an inspected key-bearing node. Rebuilding counts new
nodes and excludes the work of splitting lists. The in-order traversal
specifies set membership and the order preserved by rebuilding.
-/

@[expose] public section
namespace AlgorithmAnalysis.SearchTree

inductive Tree (α : Type) where
 | empty
 | node (l : Tree α) (a : α) (r : Tree α)
 deriving Repr

inductive Visit | key
inductive Build | node
variable {α : Type}
open Tree

def values : Tree α → List α
 | empty => []
 | node l x r => values l ++ x :: values r

def height : Tree α → ℕ
 | empty => 0
 | node l _ r => max (height l) (height r) + 1

def popMin : Tree α → Measured Visit (Option α × Tree α)
 | empty => .pure (none,empty)
 | node empty x r => ⟨(some x,r),1⟩
 | node (node l a t) x r =>
   let z := popMin (node l a t)
   ⟨(z.value.1,node z.value.2 x r),z.cost + 1⟩

def balance : List α → Measured Build (Tree α)
 | [] => .pure empty
 | x::xs =>
   let i := (x::xs).length / 2
   let a := balance ((x::xs).take i)
   let b := balance ((x::xs).drop (i+1))
   ⟨node a.value ((x::xs)[i]'(by simp [i]; omega)) b.value, a.cost + b.cost + 1⟩
termination_by xs => xs.length
decreasing_by all_goals simp; omega

theorem popMin_spec (t : Tree α) :
    let z := popMin t
    z.cost ≤ height t ∧ z.value.1.toList ++ values z.value.2 = values t ∧
      (z.value.1 = none ↔ t = empty) ∧ height z.value.2 ≤ height t := by
  induction t using popMin.induct with
  | case1 => simp [popMin, Measured.pure]
  | case2 x r => simp [popMin, height, values]
  | case3 l a t x r ih =>
    obtain ⟨cost,seq,ne,ht⟩ := ih
    simp only [popMin, height.eq_2, values.eq_2, ← List.append_assoc,
      reduceCtorEq, iff_false] at *
    exact ⟨by omega, by rw [seq],ne,by omega⟩

theorem height_lower (t : Tree α) : Nat.clog 2 ((values t).length + 1) ≤ height t := by
  apply Nat.clog_le_of_le_pow
  induction t with
  | empty => exact le_rfl
  | node l x r ihl ihr =>
    have hleft := ihl.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left (height l) (height r)))
    have hright := ihr.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right (height l) (height r)))
    rw [values, List.length_append, List.length_cons, height, Nat.pow_succ]
    omega

theorem balance_spec (xs : List α) :
    let z := balance xs
    values z.value = xs ∧ z.cost = xs.length ∧ height z.value = Nat.clog 2 (xs.length+1) := by
  induction xs using balance.induct with
  | case1 => simp [balance, Measured.pure, height, values]
  | case2 x xs i hl hr =>
    obtain ⟨vl,cl,dl⟩ := hl
    obtain ⟨vr,cr,dr⟩ := hr
    have lt : i < (x::xs).length := by simp [i]; omega
    have lsize : ((x::xs).take i).length = i := by rw [List.length_take]; omega
    have small : ((x::xs).drop (i+1)).length ≤ i := by rw [List.length_drop]; unfold i; omega
    have h := Nat.clog_mono_right 2 (Nat.succ_le_succ small)
    rw [balance]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [values, vl, vr, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
    · rw [cl,cr,lsize,List.length_drop]; omega
    · rw [height,dl,dr,lsize,max_eq_left h,
        Nat.clog_of_one_lt (by decide) (by omega : 1 < (x::xs).length + 1)]
      rw [show ((x::xs).length + 1 + 2 - 1) / 2 = i + 1 by unfold i; omega]

variable [LinearOrder α]

def Valid (t : Tree α) := (values t).Pairwise (· < ·)

def search (a : α) : Tree α → Measured Visit Bool
 | empty => .pure false
 | node l x r =>
   (Measured.mk () 1).bind fun _ =>
     if a < x then search a l else if x < a then search a r else .pure true

def put (a : α) : Tree α → Measured Visit (Tree α)
 | empty => .pure (node empty a empty)
 | node l x r =>
   (Measured.mk () 1).bind fun _ =>
     if a < x then (put a l).map fun s => node s x r
     else if x < a then (put a r).map fun s => node l x s
     else .pure (node l x r)

def erase (a : α) : Tree α → Measured Visit (Tree α)
 | empty => .pure empty
 | node l x r =>
   (Measured.mk () 1).bind fun _ =>
     if a < x then (erase a l).map fun s => node s x r
     else if x < a then (erase a r).map fun s => node l x s
     else (popMin r).map fun (y,s) => match y with
       | none => l
       | some b => node l b s

omit [LinearOrder α] in
theorem mem_node {y x : α} {l r : Tree α} :
    y ∈ values (node l x r) ↔ y ∈ values l ∨ y = x ∨ y ∈ values r := by
  rw [values, List.mem_append, List.mem_cons]

theorem valid_node {x : α} {l r : Tree α} :
    Valid (node l x r) ↔ Valid l ∧ Valid r ∧
      (∀ y ∈ values l, y < x) ∧ ∀ y ∈ values r, x < y := by
  simp only [Valid, values, List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨vl,⟨right,vr⟩,cross⟩
    exact ⟨vl,vr,fun y hy => cross _ hy _ List.mem_cons_self,right⟩
  · rintro ⟨vl,vr,left,right⟩
    refine ⟨vl,⟨right,vr⟩,?_⟩
    intro y hy z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact left y hy
    · exact (left y hy).trans (right z hz)

theorem popMin_valid {t : Tree α} (ok : Valid t) :
    let z := popMin t
    Valid z.value.2 ∧ ∀ a, z.value.1 = some a → ∀ y ∈ values z.value.2, a < y := by
  have seq := (popMin_spec t).2.1
  rw [Valid, ← seq] at ok
  obtain ⟨_,rest,first⟩ := List.pairwise_append.mp ok
  refine ⟨rest,fun a h => first _ ?_⟩
  simp [h]

theorem search_spec (a : α) (t : Tree α) (ok : Valid t) :
    (search a t).Ensures (height t) (fun b => b = true ↔ a ∈ values t) := by
  induction t with
  | empty => simp [search, Measured.Ensures, Measured.pure, height, values]
  | node l x r ihl ihr =>
    obtain ⟨vl,vr,left,right⟩ := valid_node.mp ok
    simp only [search, Measured.Ensures, Measured.bind, height, mem_node]
    split
    next h =>
      obtain ⟨cost,eq⟩ := ihl vl
      exact ⟨by omega,by simp [eq,h.ne,show a ∉ values r from fun hr => h.asymm (right _ hr)]⟩
    next h =>
      split
      next lt =>
        obtain ⟨cost,eq⟩ := ihr vr
        exact ⟨by omega,by simp [eq,lt.ne',show a ∉ values l from fun hl => lt.asymm (left _ hl)]⟩
      next ge =>
        have eq := le_antisymm (le_of_not_gt ge) (le_of_not_gt h)
        simp [Measured.pure,eq]

theorem put_spec (a : α) (t : Tree α) (ok : Valid t) :
    (put a t).Ensures (height t) (fun s => Valid s ∧ height s ≤ height t + 1 ∧
       ∀ y, y ∈ values s ↔ y = a ∨ y ∈ values t) := by
  induction t with
  | empty => simp [put, Measured.Ensures, Measured.pure, Valid, height, values]
  | node l x r ihl ihr =>
    obtain ⟨vl,vr,left,right⟩ := valid_node.mp ok
    simp only [put,Measured.Ensures,Measured.bind,height,mem_node]
    split
    next h =>
      obtain ⟨cost,v,d,mem⟩ := ihl vl
      simp only [Measured.map,height.eq_2,mem_node,mem]
      refine ⟨by omega,valid_node.mpr ⟨v,vr,?_,right⟩,by omega,by simp [or_assoc]⟩
      intro y hy
      rcases (mem y).mp hy with rfl | h'
      · exact h
      · exact left _ h'
    next h =>
      split
      next lt =>
        obtain ⟨cost,v,d,mem⟩ := ihr vr
        simp only [Measured.map,height.eq_2,mem_node,mem]
        refine ⟨by omega,valid_node.mpr ⟨vl,v,left,?_⟩,by omega,by simp [or_left_comm]⟩
        intro y hy
        rcases (mem y).mp hy with rfl | h'
        · exact lt
        · exact right _ h'
      next ge =>
        have eq := le_antisymm (le_of_not_gt ge) (le_of_not_gt h)
        simp only [Measured.pure, height.eq_2, mem_node]
        exact ⟨by omega,ok,by omega,fun _ => by rw [eq]; grind⟩

/-- Deletion filters the in-order traversal and never increases the height. -/
theorem erase_values (a : α) (t : Tree α) (ok : Valid t) :
    let s := erase a t
    s.cost ≤ height t ∧ height s.value ≤ height t ∧
      values s.value = (values t).filter (fun y => decide (y ≠ a)) := by
  induction t with
  | empty => simp [erase, Measured.pure, height, values]
  | node l x r ihl ihr =>
    obtain ⟨vl,vr,left,right⟩ := valid_node.mp ok
    have keepL (h : x ≤ a) :
        (values l).filter (fun y => decide (y ≠ a)) = values l :=
      List.filter_eq_self.mpr fun y hy => decide_eq_true (lt_of_lt_of_le (left _ hy) h).ne
    have keepR (h : a ≤ x) :
        (values r).filter (fun y => decide (y ≠ a)) = values r :=
      List.filter_eq_self.mpr fun y hy => decide_eq_true (lt_of_le_of_lt h (right _ hy)).ne'
    simp only [erase, Measured.bind, height, values, List.filter_append, List.filter_cons,
      decide_eq_true_eq]
    split
    next h =>
      obtain ⟨cost,d,mem⟩ := ihl vl
      simp only [Measured.map, height.eq_2, values.eq_2, mem, keepR h.le, ite_eq_left h.ne']
      exact ⟨by omega,by omega,trivial⟩
    next h =>
      split
      next lt =>
        obtain ⟨cost,d,mem⟩ := ihr vr
        simp only [Measured.map, height.eq_2, values.eq_2, mem, keepL lt.le, ite_eq_left lt.ne]
        exact ⟨by omega,by omega,trivial⟩
      next ge =>
        have eq := le_antisymm (le_of_not_gt ge) (le_of_not_gt h)
        rw [keepL (le_of_not_gt h), keepR (le_of_not_gt ge), ite_eq_right (not_not.mpr eq.symm)]
        obtain ⟨cost,seq,none,ht⟩ := popMin_spec r
        simp only [Measured.map]
        refine ⟨by omega,?_⟩
        cases tag : (popMin r).value.1 with
        | none =>
          have nil := none.mp tag
          simp [nil,values,height]
        | some b =>
          rw [tag] at seq
          simp only [Option.toList_some, List.singleton_append] at seq
          simp only [height.eq_2, values.eq_2, seq]
          exact ⟨by omega,trivial⟩

theorem erase_spec (a : α) (t : Tree α) (ok : Valid t) :
    (erase a t).Ensures (height t) (fun s => Valid s ∧ height s ≤ height t ∧
       ∀ y, y ∈ values s ↔ y ≠ a ∧ y ∈ values t) := by
  obtain ⟨cost,ht,mem⟩ := erase_values a t ok
  refine ⟨cost,?_,ht,?_⟩
  · rw [Valid,mem]
    exact List.Pairwise.filter _ ok
  · simp [mem,and_comm]

theorem rebalance (a : α) (t : Tree α) (ok : Valid t) :
    let u := (balance (values t)).value
    Valid u ∧ height u ≤ height t ∧ (search a u).value = (search a t).value ∧
      (search a u).cost ≤ Nat.clog 2 ((values t).length+1) := by
  obtain ⟨seq,_,ht⟩ := balance_spec (values t)
  have valid : Valid (balance (values t)).value := by rw [Valid,seq]; exact ok
  obtain ⟨cost,eq⟩ := search_spec a _ valid
  rw [seq] at eq
  rw [ht] at cost
  exact ⟨valid, ht.trans_le (height_lower t),
    Bool.eq_iff_iff.mpr (eq.trans (search_spec a t ok).2.symm), cost⟩

private theorem no_change (a : α) (t : Tree α) :
    (put a t).cost = (search a t).cost ∧
    ((search a t).value = true → (put a t).value = t) ∧
    ((search a t).value = false → (erase a t).value = t) := by
  induction t with
  | empty => simp [put, erase, search, Measured.pure]
  | node l x r ihl ihr =>
    simp only [put, erase, search, Measured.bind]
    split
    · simpa [Measured.map] using ihl
    · split
      · simpa [Measured.map] using ihr
      · simp [Measured.pure]

theorem put_cost (a : α) (t : Tree α) : (put a t).cost = (search a t).cost :=
  (no_change a t).1

theorem put_duplicate {a : α} {t : Tree α} (ok : Valid t) (mem : a ∈ values t) :
    (put a t).value = t :=
  (no_change a t).2.1 ((search_spec a t ok).2.mpr mem)

theorem erase_absent {a : α} {t : Tree α} (ok : Valid t) (absent : a ∉ values t) :
    (erase a t).value = t :=
  (no_change a t).2.2 (Bool.eq_false_iff.mpr (absent ∘ (search_spec a t ok).2.mp))

/-- A deepest key witnesses the worst successful search in every nonempty valid tree. -/
theorem search_height {t : Tree α} (ok : Valid t) (ne : t ≠ empty) :
    ∃ a ∈ values t, (search a t).cost = height t := by
  induction t with
  | empty => exact absurd rfl ne
  | node l x r ihl ihr =>
    obtain ⟨vl,vr,left,right⟩ := valid_node.mp ok
    by_cases h : height r ≤ height l
    · by_cases el : l = empty
      · subst l
        refine ⟨x,mem_node.mpr (.inr (.inl rfl)),?_⟩
        simp [search, Measured.bind, Measured.pure, height] at h ⊢
        omega
      obtain ⟨a,mem,cost⟩ := ihl vl el
      refine ⟨a,mem_node.mpr (.inl mem),?_⟩
      simp [search, Measured.bind, left _ mem, height, max_eq_left h, cost, Nat.add_comm]
    · have er : r ≠ empty := by rintro rfl; simp [height] at h
      obtain ⟨a,mem,cost⟩ := ihr vr er
      refine ⟨a,mem_node.mpr (.inr (.inr mem)),?_⟩
      simp [search, Measured.bind, right _ mem, (right _ mem).asymm, height,
        max_eq_right (le_of_not_ge h), cost, Nat.add_comm]

end AlgorithmAnalysis.SearchTree
