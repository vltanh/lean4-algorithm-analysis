module
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Bottom-up AVL deletion on ranked shapes. The recurring examples
follow the expensive-tree construction of Amani, Lai and Tarjan,
Amortized rotation cost in AVL trees (2015), arXiv:1506.03528. -/
namespace AlgorithmAnalysis.AVL

inductive Tree where
  | empty
  | node (l r : Tree)
open AlgorithmAnalysis.AVL.Tree

def size : Tree → ℕ
  | empty => 0
  | node l r => size l+size r+1
def ht : Tree → ℕ
  | empty => 0
  | node l r => max (ht l) (ht r)+1
def bank : Tree → ℕ
  | empty => 0
  | node l r => bank l+bank r+if ht l = ht r then 0 else 1
def Valid : Tree → Prop
  | empty => True
  | node l r => Valid l ∧ Valid r ∧ ht l ≤ ht r+1 ∧ ht r ≤ ht l+1

def fork (s : Bool) (x y : Tree) := if s then node x y else node y x
def near (s : Bool) : Tree → Tree
  | empty => empty
  | node x y => if s then x else y
def far (s : Bool) := near (!s)

@[simp] theorem counts (s x y) : size (fork s x y) = size x+size y+1 := by
  cases s <;> simp [fork,size,Nat.add_comm]
@[simp] theorem high (s x y) : ht (fork s x y) = max (ht x) (ht y)+1 := by
  cases s <;> simp [fork,ht,max_comm]
@[simp] theorem stored (s x y) :
    bank (fork s x y) = bank x + bank y + if ht x=ht y then 0 else 1 := by
  cases s <;> simp [fork,bank,eq_comm,Nat.add_comm]
@[simp] theorem ok (s x y) :
    Valid (fork s x y) ↔ Valid x ∧ Valid y ∧ ht x ≤ ht y+1 ∧ ht y ≤ ht x+1 := by
  cases s <;> simp [fork,Valid] ; tauto
@[simp] theorem first (s x y) : near s (fork s x y) = x := by cases s <;> rfl
@[simp] theorem last (s x y) : far s (fork s x y) = y := by cases s <;> rfl

variable {x y : Tree}
theorem view (s : Bool) (h : 0 < ht x) : ∃ l r, x = fork s l r := by
  cases x with
  | empty => simp [ht] at h
  | node l r => cases s <;> exact ⟨_,_,rfl⟩

structure Bill where
  t : Tree
  rot : ℕ

def fix (s : Bool) (a : Bill) (y : Tree) : Bill :=
  if ht y ≤ ht a.t + 1 then ⟨fork s a.t y,a.rot⟩
  else
    let l := near s y
    let r := far s y
    if ht l ≤ ht r then ⟨fork s (fork s a.t l) r,a.rot+1⟩
    else ⟨fork s (fork s a.t (near s l)) (fork s (far s l) r),a.rot+2⟩

def Bound (x : Tree) (a : Bill) :=
  Valid a.t ∧ size a.t+1=size x ∧ ht a.t ≤ ht x ∧ ht x ≤ ht a.t+1 ∧
    a.rot+bank a.t+2*ht x ≤ bank x+2+2*ht a.t

theorem repair (s : Bool) (h : Valid (fork s x y)) {a : Bill} (u : Bound x a) :
    Bound (fork s x y) (fix s a y) := by
  obtain ⟨_,v,b,c⟩ := (ok _ _ _).mp h
  obtain ⟨g,t,d,e,k⟩ := u
  rw [fix]
  split
  · simp only [Bound,ok,counts,stored,high,g,v,true_and]
    split_ifs <;> omega
  · next w =>
    obtain ⟨l,r,rfl⟩ := view s (show 0 < ht y by omega)
    rw [ok] at v
    obtain ⟨vl,vr,m,n⟩ := v
    simp only [high] at b c w
    simp only [first,last]
    split
    · simp only [Bound,ok,counts,stored,high,g,vl,vr,true_and]
      split_ifs <;> omega
    · next j =>
      obtain ⟨i,q,rfl⟩ := view s (show 0 < ht l by omega)
      rw [ok] at vl
      obtain ⟨vi,vq,p,z⟩ := vl
      simp only [high] at b c w m n j
      simp only [first,last,Bound,ok,counts,stored,high,g,vi,vq,vr,true_and]
      split_ifs <;> omega

def erase : Tree → ℕ → Bill
  | empty,_ => ⟨empty,0⟩
  | node l r,i =>
    if i<size l then fix true (erase l i) r
    else if size r = 0 then ⟨l,0⟩
    else fix false (erase r (i-size l-1)) l

theorem charge (h : Valid x) (i : ℕ) (p : i < size x) : Bound x (erase x i) := by
  induction x generalizing i with
  | empty => simp [size] at p
  | node l r a b =>
    rw [erase]
    have v := h
    rw [Valid] at v
    rw [size] at p
    split
    · next e => exact repair true h (a v.1 i e)
    split
    · cases r with
      | empty =>
        simp only [Bound,bank,size,ht]
        refine ⟨v.1,?_⟩
        simp only [ht] at v
        simp only [Nat.max_zero,Nat.add_zero,Nat.zero_add]
        refine ⟨trivial,?_⟩
        split_ifs <;> omega
      | node => simp [size] at *
    · exact repair false h (b v.2.1 _ (by omega))

inductive Deletes : Tree → Tree → ℕ → ℕ → Prop
  | nil {x : Tree} : Deletes x x 0 0
  | cons {x y : Tree} {i n k : ℕ} : i < size x → Deletes (erase x i).t y n k →
      Deletes x y (n+1) ((erase x i).rot+k)

theorem total (h : Valid x) {n k : ℕ} (run : Deletes x y n k) :
    Valid y ∧ size y+n = size x ∧ k + bank y + 2*ht x ≤ bank x + 2*n + 2*ht y := by
  induction run with
  | nil => exact ⟨h,by omega,by omega⟩
  | cons p _ ih =>
    obtain ⟨a,b,_,_,u⟩ := charge h _ p
    obtain ⟨v,e,g⟩ := ih a
    exact ⟨v,by omega,by omega⟩

theorem all_deleted (h : Valid x) {n k : ℕ} (run : Deletes x empty n k) :
    k + 2*ht x ≤ 3*n := by
  have u (t : Tree) : bank t ≤ size t := by
    induction t with
    | empty => exact le_rfl
    | node _ _ l r => rw [size,bank]; split <;> omega
  obtain ⟨_,e,b⟩ := total h run
  simp only [bank,size,ht] at b e
  have := u x; omega

end AlgorithmAnalysis.AVL
