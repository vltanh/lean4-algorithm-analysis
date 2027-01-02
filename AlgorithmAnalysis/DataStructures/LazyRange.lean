module
public import AlgorithmAnalysis.DataStructures.SegmentTree
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Persistent sparse segment trees with affine tags
Uniform subtrees take one constructor at any height. A full-cover operation
composes one tag, a partial operation pushes only to the next two children.
The result pairs the new tree with the old sum on the requested interval.
-/
@[expose] public section
namespace AlgorithmAnalysis.LazyRange
open Measured

structure Tag where
  a : ℤ
  b : ℤ
  deriving Repr

def Tag.eval (f : Tag) (x : ℤ) := f.a * x + f.b
def Tag.after (f g : Tag) : Tag := ⟨f.a * g.a, f.a * g.b + f.b⟩
def Tag.total (f : Tag) (n : ℕ) (s : ℤ) := f.a * s + n * f.b
def neutral : Tag := ⟨1,0⟩
def assign (v : ℤ) : Tag := ⟨0,v⟩
def increase (v : ℤ) : Tag := ⟨1,v⟩

theorem Tag.compose (f g : Tag) : (f.after g).eval = f.eval ∘ g.eval := by
  funext x
  simp only [after,eval,Function.comp_apply]
  ring

theorem Tag.sum (f : Tag) (xs : List ℤ) :
    (xs.map f.eval).sum = f.total xs.length xs.sum := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,total,List.length_cons,Nat.cast_succ,eval]
    ring

inductive Tree where
  | fill (x : ℤ)
  | fork (s : ℤ) (f : Tag) (l r : Tree)
  deriving Repr
open Tree

def read (h : ℕ) : Tree → ℤ
  | fill x => (2^h : ℕ) * x
  | fork s _ _ _ => s

def cover (f : Tag) (h : ℕ) : Tree → Tree
  | fill x => fill (f.eval x)
  | fork s g l r => fork (f.total (2^h) s) (f.after g) l r

def push (h : ℕ) : Tree → Tree × Tree
  | fill x => (fill x,fill x)
  | fork _ f l r => (cover f h l,cover f h r)

def combine (h : ℕ) (l r : Tree) : Tree :=
  fork (read h l + read h r) neutral l r

inductive Valid : ℕ → Tree → List ℤ → Prop
  | fill (h x) : Valid h (.fill x) (List.replicate (2^h) x)
  | fork {h l r xs ys s} (f : Tag) (left : Valid h l xs) (right : Valid h r ys)
      (cached : s = ((xs ++ ys).map f.eval).sum) :
      Valid (h+1) (.fork s f l r) ((xs ++ ys).map f.eval)

variable {h : ℕ} {t : Tree} {xs : List ℤ}
theorem Valid.info (v : Valid h t xs) : xs.length = 2^h ∧ read h t = xs.sum := by
  induction v with
  | fill h x => simp [read,List.sum_replicate]
  | fork f _ _ c a b => exact ⟨by simp [a.1,b.1,pow_succ,mul_two],c⟩

theorem Valid.covered (v : Valid h t xs) (g : Tag) :
    Valid h (cover g h t) (xs.map g.eval) := by
  have len := v.info.1
  cases v with
  | fill h x => simp only [cover,List.map_replicate]; exact .fill _ _
  | fork f a b c =>
    rw [cover,List.map_map,← Tag.compose]
    apply Valid.fork _ a b
    rw [Tag.compose,← List.map_map,Tag.sum g,len,c]

theorem Valid.pushed (v : Valid (h+1) t xs) :
    ∃ a b, xs = a ++ b ∧ Valid h (push h t).1 a ∧ Valid h (push h t).2 b := by
  cases v with
  | fill _ x =>
    exact ⟨_,_,by rw [pow_succ,mul_two,List.replicate_add],.fill h x,.fill h x⟩
  | fork f a b _ => exact ⟨_,_,List.map_append, a.covered f,b.covered f⟩

theorem joined {u : Tree} {ys : List ℤ} (a : Valid h t xs) (b : Valid h u ys) :
    Valid (h+1) (combine h t u) (xs ++ ys) := by
  have iden : neutral.eval = id := by funext x; simp [neutral,Tag.eval]
  have eq : read h t + read h u = ((xs ++ ys).map neutral.eval).sum := by
    simp [iden,a.info.2,b.info.2]
  simpa only [iden,List.map_id,combine] using Valid.fork neutral a b eq

inductive Event | split
def run (f : Tag) : ℕ → Tree → ℕ → ℕ → Measured Event (Tree × ℤ)
  | 0,t,i,j =>
    .pure (if i = 0 ∧ 0 < j then (cover f 0 t,read 0 t) else (t,0))
  | h+1,t,i,j =>
    if j ≤ i ∨ 2^(h+1) ≤ i then .pure (t,0)
    else if i = 0 ∧ 2^(h+1) ≤ j then .pure (cover f (h+1) t,read (h+1) t)
    else
      let p := push h t
      (run f h p.1 i j).bind fun a =>
        (run f h p.2 (i-2^h) (j-2^h)).bind fun b =>
          tick Event (combine h a.1 b.1, a.2+b.2)

def edit (f : Tag) : ℕ → ℕ → List ℤ → List ℤ
  | _,_,[] => []
  | i,j,x::xs =>
    (if i = 0 ∧ 0 < j then f.eval x else x) :: edit f (i-1) (j-1) xs

theorem edit_append (f : Tag) (i j : ℕ) (a b : List ℤ) :
    edit f i j (a ++ b) = edit f i j a ++ edit f (i-a.length) (j-a.length) b := by
  induction a generalizing i j with
  | nil => simp [edit]
  | cons x a ih =>
    simp only [List.cons_append,edit,ih,List.length_cons,Nat.sub_sub]
    rw [Nat.add_comm 1]

theorem edit_empty (f : Tag) {i j : ℕ} (e : j ≤ i ∨ xs.length ≤ i) :
    edit f i j xs = xs := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at e
    rw [edit,ite_eq_right (by omega),ih (by omega)]

theorem edit_full (f : Tag) {j : ℕ} (e : xs.length ≤ j) :
    edit f 0 j xs = xs.map f.eval := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at e
    rw [edit,ite_eq_left (by omega),Nat.zero_sub,ih (by omega),List.map_cons]

private theorem split_list (xs ys : List ℤ) (i j : ℕ) :
    ((xs ++ ys).take j).drop i =
      (xs.take j).drop i ++ (ys.take (j-xs.length)).drop (i-xs.length) := by
  rw [List.take_append,List.drop_append]
  by_cases h : xs.length ≤ j
  · rw [show (xs.take j).length = xs.length by rw [List.length_take]; omega]
  · rw [show j-xs.length = 0 by omega]; simp

theorem Valid.correct (v : Valid h t xs) (f : Tag) (i j : ℕ) :
    Valid h (run f h t i j).value.1 (edit f i j xs) ∧
    (run f h t i j).value.2 = ((xs.take j).drop i).sum := by
  induction h generalizing t xs i j with
  | zero =>
    cases v with
    | fill _ x =>
      cases i <;> cases j <;>
        simp [run,edit,Measured.pure,cover,read] <;> exact Valid.fill 0 _
  | succ h ih =>
    obtain ⟨len,eq⟩ := v.info
    rw [run]
    split
    next e =>
      rw [edit_empty f (by omega),List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      exact ⟨v,rfl⟩
    split
    next e =>
      rw [e.1,edit_full f (by omega),List.take_of_length_le (by omega),List.drop_zero]
      exact ⟨v.covered f,eq⟩
    obtain ⟨a,b,rfl,vl,vr⟩ := v.pushed
    obtain ⟨al,sl⟩ := ih vl i j
    obtain ⟨ar,sr⟩ := ih vr (i-2^h) (j-2^h)
    simp only [Measured.bind,tick,edit_append,split_list,vl.info.1,List.sum_append,sl,sr]
    exact ⟨joined al ar,trivial⟩

/-- Erase all data and compare to the ordinary perfect tree's query. -/
theorem same_cost (f : Tag) (t : Tree) (h i j : ℕ)
    (u : SegmentTree.Tree ℕ) (ok : SegmentTree.Valid h u) :
    (run f h t i j).cost = (SegmentTree.query h u i j).cost := by
  induction h generalizing i j t u with
  | zero => rfl
  | succ h ih =>
    cases u with
    | leaf => cases ok
    | branch l p r =>
      rw [run,SegmentTree.query]
      split
      · rfl
      split
      · rfl
      have ⟨a,b,_⟩ := ok
      simp only [Measured.bind,tick,ih (push h t).1 i j l a,ih (push h t).2 _ _ r b]

theorem worst (f : Tag) (t : Tree) (h : ℕ) :
    (∀ i j, (run f h t i j).cost ≤ 2*h-1) ∧
    ∃ i j, i ≤ j ∧ j ≤ 2^h ∧ (run f h t i j).cost = 2*h-1 := by
  have ok := (SegmentTree.build_spec (fun _ => (1:ℕ)) h 0).1
  simpa only [same_cost f t h _ _ _ ok] using SegmentTree.query_worst _ _ ok

def nodes : Tree → ℕ
  | fill _ => 1
  | fork _ _ l r => nodes l + nodes r + 1

@[simp] theorem cover_nodes (f : Tag) (h : ℕ) (t : Tree) :
    nodes (cover f h t) = nodes t := by cases t <;> rfl

theorem growth (f : Tag) (h : ℕ) (t : Tree) (i j : ℕ) :
    nodes (run f h t i j).value.1 ≤ nodes t + 2*(run f h t i j).cost := by
  induction h generalizing i j t with
  | zero =>
    simp only [run,Measured.pure]
    split <;> simp
  | succ h ih =>
    rw [run]
    split
    · simp [Measured.pure]
    split
    · simp [Measured.pure]
    have p : nodes (push h t).1 + nodes (push h t).2 ≤ nodes t + 1 := by
      cases t <;> simp [push,nodes]; omega
    have := ih (push h t).1 i j
    have := ih (push h t).2 (i-2^h) (j-2^h)
    simp only [Measured.bind,tick,combine,nodes]
    omega

/-- Preserve all old versions by returning a fresh root for each edit. -/
def batchEdit (h : ℕ) (t : Tree) : List (Tag × ℕ × ℕ) → Measured Event Tree
  | [] => .pure t
  | (f,i,j)::rest => (run f h t i j).bind fun z => batchEdit h z.1 rest

theorem batch_spec (v : Valid h t xs) (q : List (Tag × ℕ × ℕ)) :
    let r := batchEdit h t q
    Valid h r.value (q.foldl (fun l (f,i,j) => edit f i j l) xs) ∧
      r.cost ≤ q.length*(2*h-1) ∧ nodes r.value ≤ nodes t + 2*r.cost := by
  induction q generalizing t xs with
  | nil => exact ⟨v,by simp [batchEdit,Measured.pure],by simp [batchEdit,Measured.pure]⟩
  | cons entry q ih =>
    obtain ⟨f,i,j⟩ := entry
    obtain ⟨a,b,c⟩ := ih (v.correct f i j).1
    have := (worst f t h).1 i j
    have := growth f h t i j
    simp only [batchEdit,Measured.bind,List.length_cons,List.foldl_cons,Nat.succ_mul q.length]
    exact ⟨a,by omega,by omega⟩

end AlgorithmAnalysis.LazyRange
