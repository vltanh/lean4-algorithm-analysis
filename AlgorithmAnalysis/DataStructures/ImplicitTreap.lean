module
public import AlgorithmAnalysis.DataStructures.RangeSums

/-!
# Implicit treaps with lazy reversal

The inorder sequence supplies the keys. Each node caches its size and
signed sum. A pending reversal changes the orientation of the entire
subtree, including both children. Priorities are supplied with the input.
Height bounds count nonempty split visits and root comparisons in a join.
-/

@[expose] public section
namespace AlgorithmAnalysis.ImplicitTreap
open Measured

inductive Tree where
  | empty
  | node (priority : ℕ) (item : ℤ) (size : ℕ) (sum : ℤ) (rev : Bool) (l r : Tree)
  deriving Repr

open Tree

def count : Tree → ℕ
  | empty => 0
  | node _ _ n _ _ _ _ => n

def total : Tree → ℤ
  | empty => 0
  | node _ _ _ s _ _ _ => s

def priority : Tree → ℕ
  | empty => 0
  | node p _ _ _ _ _ _ => p

def height : Tree → ℕ
  | empty => 0
  | node _ _ _ _ _ l r => max (height l) (height r)+1

def values : Tree → List ℤ
  | empty => []
  | node _ x _ _ rev l r =>
    let xs := values l ++ x::values r
    if rev then xs.reverse else xs

def Valid : Tree → Prop
  | empty => True
  | node p x n s _ l r =>
    Valid l ∧ Valid r ∧ priority l ≤ p ∧ priority r ≤ p ∧
    n = count l + count r + 1 ∧ s = total l + (x + total r)

theorem Valid.cache {t : Tree} (ok : Valid t) :
    count t = (values t).length ∧ total t = (values t).sum ∧ height t ≤ count t := by
  induction t with
  | empty => exact ⟨rfl,rfl,le_rfl⟩
  | node p x n s rev l r ih jh =>
    obtain ⟨a,b,_,_,c,d⟩ := ok
    obtain ⟨u,v,e⟩ := ih a
    obtain ⟨y,z,f⟩ := jh b
    change n = _ ∧ s = _ ∧ height _ ≤ n
    cases rev <;> simp [values,height,c,d,u,v,y,z] <;> omega

def toggle : Tree → Tree
  | empty => empty
  | node p x n s f l r => node p x n s (!f) l r

@[simp] theorem toggle_values (t : Tree) : values (toggle t) = (values t).reverse := by
  cases t with
  | empty => rfl
  | node _ _ _ _ f _ _ => cases f <;> simp [toggle,values]

@[simp] theorem toggle_height (t : Tree) : height (toggle t) = height t := by cases t <;> rfl
@[simp] theorem toggle_priority (t : Tree) : priority (toggle t) = priority t := by cases t <;> rfl

theorem Valid.toggle_ok {t : Tree} (v : Valid t) : Valid (toggle t) := by
  cases t <;> exact v

def left (f : Bool) (l r : Tree) := if f then toggle r else l
def right (f : Bool) (l r : Tree) := if f then toggle l else r

theorem shorter (f : Bool) (l r : Tree) :
    height (left f l r) ≤ max (height l) (height r) ∧
    height (right f l r) ≤ max (height l) (height r) := by
  cases f <;> simp [left,right]

theorem expose {p x n s f l r} (v : Valid (node p x n s f l r)) :
    Valid (left f l r) ∧ Valid (right f l r) ∧
    priority (left f l r) ≤ p ∧ priority (right f l r) ≤ p ∧
    values (node p x n s f l r) = values (left f l r) ++ x::values (right f l r) := by
  obtain ⟨a,b,c,d,_,_⟩ := v
  cases f
  · exact ⟨a,b,c,d,rfl⟩
  · refine ⟨b.toggle_ok,a.toggle_ok,?_,?_,?_⟩ <;> simp [left,right,values,c,d]

def pack (p : ℕ) (x : ℤ) (l r : Tree) :=
  node p x (count l+count r+1) (total l+(x+total r)) false l r

theorem pack_ok {l r : Tree} {p : ℕ} {x : ℤ} (a : Valid l) (b : Valid r)
    (c : priority l ≤ p) (d : priority r ≤ p) : Valid (pack p x l r) :=
  ⟨a,b,c,d,rfl,rfl⟩

@[simp] theorem pack_values (p x l r) : values (pack p x l r) = values l ++ x::values r := rfl
@[simp] theorem pack_priority (p x l r) : priority (pack p x l r) = p := rfl
@[simp] theorem pack_height (p x l r) : height (pack p x l r) = max (height l) (height r)+1 := rfl

inductive Visit | node

def cut : Tree → ℕ → Measured Visit (Tree × Tree)
  | empty, _ => .pure (empty,empty)
  | node p x _ _ f l r,i =>
    let a := left f l r
    let b := right f l r
    if i ≤ count a then
      (cut a i).bind fun z => tick Visit (z.1,pack p x z.2 b)
    else
      (cut b (i-count a-1)).bind fun z => tick Visit (pack p x a z.1,z.2)
termination_by t _ => height t
decreasing_by all_goals simp only [height]; have := shorter f l r; omega

structure Parts (t : Tree) (i : ℕ) (z : Measured Visit (Tree × Tree)) : Prop where
  left_ok : Valid z.value.1
  right_ok : Valid z.value.2
  first : values z.value.1 = (values t).take i
  rest : values z.value.2 = (values t).drop i
  pri_left : priority z.value.1 ≤ priority t
  pri_right : priority z.value.2 ≤ priority t
  height_left : height z.value.1 ≤ height t
  height_right : height z.value.2 ≤ height t
  cost : z.cost ≤ height t

theorem cut_spec (t : Tree) (v : Valid t) (i : ℕ) : Parts t i (cut t i) := by
  cases t with
  | empty =>
    rw [cut]
    exact ⟨trivial,trivial,by simp [values,Measured.pure],by simp [values,Measured.pure],
      le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | node p x n s f l r =>
    obtain ⟨a,b,c,d,e⟩ := expose v
    obtain ⟨h,j⟩ := shorter f l r
    rw [cut]
    dsimp only
    split
    next le =>
      have z := cut_spec _ a i
      have fit := le.trans a.cache.1.le
      simp only [Measured.bind,tick]
      refine ⟨z.left_ok,pack_ok z.right_ok b (z.pri_right.trans c) d,
        ?_,?_,z.pri_left.trans c,le_rfl,?_,?_,?_⟩
      · rw [e,List.take_append_of_le_length fit,z.first]
      · rw [e,List.drop_append_of_le_length fit,pack_values,z.rest]
      · exact z.height_left.trans (h.trans (Nat.le_succ _))
      · rw [pack_height,height]
        exact Nat.succ_le_succ (max_le (z.height_right.trans h) j)
      · exact Nat.succ_le_succ (z.cost.trans h)
    next gt =>
      have z := cut_spec _ b (i-count (left f l r)-1)
      have len := a.cache.1
      have lt : (values (left f l r)).length < i := by omega
      have delta : i - (values (left f l r)).length = i - count (left f l r) - 1 + 1 := by omega
      simp only [Measured.bind,tick]
      refine ⟨pack_ok a z.left_ok c (z.pri_left.trans d),z.right_ok,
        ?_,?_,le_rfl,z.pri_right.trans d,?_,?_,?_⟩
      · rw [e,List.take_append,List.take_of_length_le lt.le,delta,List.take_succ_cons,
            pack_values,z.first]
      · rw [e,List.drop_append,List.drop_eq_nil_of_le lt.le,List.nil_append,delta,
            List.drop_succ_cons,z.rest]
      · rw [pack_height,height]
        exact Nat.succ_le_succ (max_le h (z.height_left.trans j))
      · exact z.height_right.trans (j.trans (Nat.le_succ _))
      · exact Nat.succ_le_succ (z.cost.trans j)
termination_by height t
decreasing_by all_goals subst t; simp only [height]; omega

/-- Join consecutive sequences. The left root wins a priority tie. -/
def join : Tree → Tree → Measured Visit Tree
  | empty, t => .pure t
  | node p x n s f l r, empty => .pure (node p x n s f l r)
  | node p x n c f l r, node q y m d g u v =>
    if q ≤ p then
      (join (right f l r) (node q y m d g u v)).bind fun z =>
        tick Visit (pack p x (left f l r) z)
    else
      (join (node p x n c f l r) (left g u v)).bind fun z =>
        tick Visit (pack q y z (right g u v))
termination_by t u => height t + height u
decreasing_by all_goals simp only [height]; have := shorter f l r; have := shorter g u v; omega

structure Joined (t u : Tree) (z : Measured Visit Tree) : Prop where
  valid : Valid z.value
  contents : values z.value = values t ++ values u
  maxprio : priority z.value = max (priority t) (priority u)
  depth : height z.value ≤ height t + height u
  cost : z.cost ≤ height t + height u - 1

theorem join_spec (t u : Tree) (vt : Valid t) (vu : Valid u) : Joined t u (join t u) := by
  cases t with
  | empty =>
    rw [join]
    exact ⟨vu,rfl,by simp [Measured.pure,priority],by simp [Measured.pure,height],Nat.zero_le _⟩
  | node p x n c f l r =>
    cases u with
    | empty =>
      rw [join]
      exact ⟨vt,by simp [Measured.pure,values],by simp [Measured.pure,priority],
        by simp [Measured.pure,height],Nat.zero_le _⟩
    | node q y m d g a b =>
      obtain ⟨vl,vr,pl,pr,et⟩ := expose vt
      obtain ⟨va,vb,pa,pb,eu⟩ := expose vu
      obtain ⟨hl,hr⟩ := shorter f l r
      obtain ⟨ha,hb⟩ := shorter g a b
      rw [join]
      split
      next le =>
        have z := join_spec _ _ vr vu
        have h := z.depth
        have e := z.cost
        simp only [height] at h e
        simp only [Measured.bind,tick]
        refine ⟨pack_ok vl z.valid pl ?_,?_,?_,?_,?_⟩
        · rw [z.maxprio]; exact max_le pr le
        · rw [pack_values,z.contents,et,List.append_assoc,List.cons_append]
        · exact (max_eq_left le).symm
        · rw [pack_height,height,height]; omega
        · dsimp only; rw [height,height]; omega
      next gt =>
        have z := join_spec _ _ vt va
        have h := z.depth
        have e := z.cost
        simp only [height] at h e
        simp only [Measured.bind,tick]
        refine ⟨pack_ok z.valid vb ?_ pb,?_,?_,?_,?_⟩
        · rw [z.maxprio]; exact max_le (le_of_not_ge gt) pa
        · rw [pack_values,z.contents,eu,List.append_assoc]
        · exact (max_eq_right (le_of_not_ge gt)).symm
        · rw [pack_height,height,height]; omega
        · dsimp only; rw [height,height]; omega
termination_by height t + height u
decreasing_by all_goals subst_vars; simp only [height]; omega

def single (p : ℕ) (x : ℤ) := pack p x empty empty

def build : List (ℕ × ℤ) → Measured Visit Tree
  | [] => .pure empty
  | (p,x)::xs => (build xs).bind (join (single p x))

theorem build_spec (xs : List (ℕ × ℤ)) :
    let z := build xs
    Valid z.value ∧ values z.value = xs.map Prod.snd ∧
    z.cost ≤ xs.length * (xs.length-1)/2 := by
  suffices Valid (build xs).value ∧ values (build xs).value = xs.map Prod.snd ∧
      (build xs).cost ≤ ∑ i ∈ Finset.range xs.length, i by rwa [Finset.sum_range_id] at this
  induction xs with
  | nil => exact ⟨trivial,rfl,Nat.zero_le _⟩
  | cons a xs ih =>
    obtain ⟨p,x⟩ := a
    have one : Valid (single p x) :=
      pack_ok trivial trivial (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨v,e,c⟩ := ih
    have h := join_spec _ _ one v
    have b := h.cost
    have z := v.cache.2.2
    rw [v.cache.1,e,List.length_map] at z
    rw [show height (single p x) = 1 by rfl] at b
    simp only [build,Measured.bind,List.map_cons,List.length_cons,Finset.sum_range_succ]
    exact ⟨h.valid,by rw [h.contents,e]; rfl,Nat.add_le_add c (by omega)⟩

def ascending (p : ℕ) : ℕ → List (ℕ × ℤ)
  | 0 => []
  | n+1 => (p,0)::ascending (p+1) n

def chain (p : ℕ) : ℕ → Tree
  | 0 => empty
  | n+1 => pack (p+n) 0 (chain p n) empty

private theorem extend (p n : ℕ) :
    join (single p 0) (chain (p+1) n) = ⟨chain p (n+1),n⟩ := by
  induction n with
  | zero => rw [chain,single,pack,join]; rfl
  | succ n ih =>
    rw [chain,chain]
    unfold single pack at *
    rw [join,ite_eq_right (by omega)]
    simp only [Measured.bind,tick,left,right,Bool.false_eq_true,ite_false,ih]
    rw [show p+1+n=p+(n+1) by omega]; rfl

theorem build_sharp (p n : ℕ) :
    (ascending p n).length = n ∧ build (ascending p n) = ⟨chain p n,n*(n-1)/2⟩ := by
  induction n generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨size,eq⟩ := ih (p+1)
    simp only [ascending,List.length_cons,size,build,Measured.bind,eq,extend]
    rw [← Finset.sum_range_id,← Finset.sum_range_id,Finset.sum_range_succ]
    exact ⟨trivial,rfl⟩

def rangeSum (t : Tree) (l r : ℕ) : Measured Visit ℤ :=
  (cut t l).bind fun x => (cut x.2 (r-l)).map fun y => total y.1

theorem rangeSum_spec {t : Tree} (v : Valid t) (l r : ℕ) :
    (rangeSum t l r).Ensures (2 * height t) (· = ((values t).take r |>.drop l).sum) := by
  have x := cut_spec t v l
  have y := cut_spec _ x.right_ok (r-l)
  refine ⟨?_,?_⟩
  · rw [Nat.two_mul]
    exact Nat.add_le_add x.cost (y.cost.trans x.height_right)
  · simp only [rangeSum,Measured.bind,Measured.map,y.left_ok.cache.2.1,y.first,x.rest,List.drop_take]

def reverseRange (t : Tree) (l r : ℕ) : Measured Visit Tree :=
  (cut t l).bind fun a =>
    (cut a.2 (r-l)).bind fun b =>
      (join a.1 (toggle b.1)).bind fun s =>
        join s b.2

theorem reverse_spec {t : Tree} (v : Valid t) (l r : ℕ) (le : l ≤ r) :
    let z := reverseRange t l r
    Valid z.value ∧
    values z.value = (values t).take l ++ ((values t).take r |>.drop l).reverse ++
      (values t).drop r ∧ height z.value ≤ 3 * height t ∧ z.cost ≤ 7 * height t := by
  have a := cut_spec t v l
  have b := cut_spec _ a.right_ok (r-l)
  have c := join_spec _ _ a.left_ok b.left_ok.toggle_ok
  have d := join_spec _ _ c.valid b.right_ok
  have e := a.height_left
  have f := a.height_right
  have g := b.height_left
  have k := b.height_right
  have m := c.depth
  rw [toggle_height] at m
  simp only [reverseRange,Measured.bind]
  refine ⟨d.valid,?_,?_,?_⟩
  · rw [d.contents,c.contents,toggle_values,b.first,b.rest,a.first,a.rest,List.drop_drop,
        Nat.add_sub_of_le le,List.drop_take]
  · have := d.depth
    omega
  · have := a.cost
    have := b.cost
    have charge := c.cost
    rw [toggle_height] at charge
    have := d.cost
    omega

end AlgorithmAnalysis.ImplicitTreap
