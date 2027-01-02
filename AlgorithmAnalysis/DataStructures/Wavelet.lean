module
public import AlgorithmAnalysis.DataStructures.RangeRank

/-! A wavelet tree stably partitions each level in a single scan. Prefix
ranks translate the two endpoints to positions in either child. Empty
branches store a leaf independently of the remaining universe height. -/

@[expose] public section
namespace AlgorithmAnalysis.Wavelet
open Measured RangeRank

inductive Tree where
  | empty
  | node (rank : Array ℕ) (left right : Tree)
  deriving Repr

inductive Comparison | threshold

def advance (m count x : ℕ) := if x < m then count+1 else count

def divide (m count : ℕ) : List ℕ → Measured Comparison (List ℕ × List ℕ × List ℕ)
  | [] => .pure ([count],[],[])
  | x::xs =>
    if x < m then
      let z := divide m (count+1) xs
      ⟨(count::z.value.1,x::z.value.2.1,z.value.2.2), z.cost+1⟩
    else
      let z := divide m count xs
      ⟨(count::z.value.1,z.value.2.1,(x-m)::z.value.2.2), z.cost+1⟩

theorem divide_spec (m count : ℕ) (xs : List ℕ) :
    (divide m count xs).value = (xs.scanl (advance m) count, low m xs, high m xs) ∧
    (divide m count xs).cost = xs.length := by
  induction xs generalizing count with
  | nil => rw [List.scanl_nil]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [divide,List.scanl_cons,advance,low,high,List.filter_cons,decide_eq_true_eq,
      List.length_cons]
    by_cases h : x < m
    · simp [h,not_le_of_gt h,(ih (count+1)).1,(ih (count+1)).2,low,high]
    · simp [h,le_of_not_gt h,(ih count).1,(ih count).2,low,high]

def build : ℕ → List ℕ → Measured Comparison Tree
  | 0,_ => .pure .empty
  | _+1,[] => .pure .empty
  | h+1,x::xs =>
    (divide (2^h) 0 (x::xs)).bind fun z =>
      (build h z.2.1).bind fun u =>
        (build h z.2.2).map fun v => .node z.1.toArray u v

inductive Represents : Tree → ℕ → List ℕ → Prop
  | empty (h) : Represents .empty h []
  | leaf (xs) : Represents .empty 0 xs
  | node {h xs u v} (l : Represents u h (low (2^h) xs)) (r : Represents v h (high (2^h) xs)) :
      Represents (.node (xs.scanl (advance (2^h)) 0).toArray u v) (h+1) xs

theorem build_spec (h : ℕ) (xs : List ℕ) :
    Represents (build h xs).value h xs ∧ (build h xs).cost = h * xs.length := by
  induction h generalizing xs with
  | zero => exact ⟨.leaf _,(Nat.zero_mul _).symm⟩
  | succ h ih =>
    cases xs with
    | nil => exact ⟨.empty _, (Nat.mul_zero _).symm⟩
    | cons a xs =>
      obtain ⟨v,c⟩ := divide_spec (2^h) 0 (a::xs)
      obtain ⟨p,b⟩ := ih (low (2^h) (a::xs))
      obtain ⟨q,d⟩ := ih (high (2^h) (a::xs))
      simp only [build,Measured.bind,Measured.map,v,c,b,d]
      refine ⟨.node p q,?_⟩
      rw [← Nat.mul_add,lengths,Nat.succ_mul,Nat.add_comm]

theorem position {i : ℕ} {xs : List ℕ} (hi : i ≤ xs.length) (m : ℕ) :
    (xs.scanl (advance m) 0).toArray[i]? = some (low m (xs.take i)).length := by
  have eq (ys : List ℕ) (k : ℕ) : ys.foldl (advance m) k = k + (low m ys).length := by
    induction ys generalizing k with
    | nil => rfl
    | cons a ys ih =>
      rw [List.foldl_cons,ih]
      simp only [low,List.filter_cons,decide_eq_true_eq,advance]
      split
      · rw [List.length_cons]; omega
      · rfl
  rw [List.getElem?_toArray,List.getElem?_scanl,ite_eq_left hi,eq,Nat.zero_add]

structure Window where
  t : Tree
  l : ℕ
  r : ℕ

def split : Window → ℕ × Window × Window
  | ⟨.empty,_,_⟩ => (0,⟨.empty,0,0⟩,⟨.empty,0,0⟩)
  | ⟨.node rank u v,l,r⟩ =>
    let a := rank[l]?.getD 0
    let b := rank[r]?.getD 0
    (b-a,⟨u,a,b⟩,⟨v,l-a,r-b⟩)

def On (w : Window) (h : ℕ) (xs : List ℕ) : Prop :=
  ∃ ys, Represents w.t h ys ∧ w.l ≤ w.r ∧ w.r ≤ ys.length ∧ xs = slice ys w.l w.r

private theorem project (f : List ℕ → List ℕ)
    (append : ∀ xs ys, f (xs++ys) = f xs ++ f ys) (h : ℕ)
    {t ys l r} (rep : Represents t h (f ys)) (le : l ≤ r) :
    On ⟨t,(f (ys.take l)).length,(f (ys.take r)).length⟩ h (f (slice ys l r)) := by
  have e := congrArg f (partition (xs:=ys) le)
  have p := congrArg f (List.take_append_drop r ys)
  rw [append] at e p
  refine ⟨_,rep,?_,?_,?_⟩
  · dsimp only; rw [← e,List.length_append]; omega
  · dsimp only; rw [← p,List.length_append]; omega
  · dsimp only [slice]
    rw [← p,List.take_left,← e,List.drop_left]; rfl

theorem split_spec (w : Window) (h : ℕ) (xs : List ℕ) (v : On w (h+1) xs) :
    (split w).1 = (low (2^h) xs).length ∧
    On (split w).2.1 h (low (2^h) xs) ∧ On (split w).2.2 h (high (2^h) xs) := by
  obtain ⟨t,l,r⟩ := w
  obtain ⟨ys,rep,le,bnd,rfl⟩ := v
  dsimp only at *
  cases rep with
  | empty =>
    have nil : On ⟨.empty,0,0⟩ h [] := ⟨[],.empty _,le_rfl,le_rfl,rfl⟩
    simpa [split,slice,low,high] using (show 0=0 ∧ _ ∧ _ from ⟨rfl,nil,nil⟩)
  | @node _ _ u v a b =>
    simp only [split,position bnd,position (le.trans bnd),Option.getD_some]
    have size (i : ℕ) (hi : i ≤ ys.length) :
        i - (low (2^h) (ys.take i)).length = (high (2^h) (ys.take i)).length := by
      have := lengths (2^h) (ys.take i)
      rw [List.length_take_of_le hi] at this
      omega
    rw [size l (le.trans bnd),size r bnd]
    refine ⟨?_,project _ (low_append _) h a le,project _ (high_append _) h b le⟩
    have cut := congrArg (low (2^h)) (partition (xs:=ys) le)
    rw [low_append] at cut
    rw [← cut,List.length_append,Nat.add_sub_cancel_left]

def query (t : Tree) (h l r k : ℕ) := descend split h ⟨t,l,r⟩ k

theorem query_spec {t h xs} (v : Represents t h xs) (b : Bounded h xs)
    {l r k : ℕ} (le : l ≤ r) (hi : r ≤ xs.length) (hk : k < r-l) :
    let z := query t h l r k
    Selects (slice xs l r) k z.value ∧ z.cost = h :=
  descend_spec split On split_spec (s:=⟨t,l,r⟩) ⟨xs,v,le,hi,rfl⟩ (b.slice_bound l r)
    (by rw [slice_length hi]; exact hk)

end AlgorithmAnalysis.Wavelet
