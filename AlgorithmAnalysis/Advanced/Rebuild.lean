module
public import AlgorithmAnalysis.DataStructures.SearchTree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Eager scapegoat rebuilding. On the return path rebuild any
subtree with a child larger than two thirds of its nodes. Size denotes
a cached field. Rebuilding counts inorder entries and median node
constructions in the indexed segment model. -/
@[expose] public section
namespace AlgorithmAnalysis.Rebuild
open SearchTree SearchTree.Tree
variable {α : Type}

def size (t : SearchTree.Tree α) := (values t).length
def GoodSize (l r : ℕ) := 3*max l r ≤ 2*(l+r+1)
instance (l r : ℕ) : Decidable (GoodSize l r) := inferInstanceAs (Decidable (_ ≤ _))
def Balanced : SearchTree.Tree α → Prop
  | empty => True
  | node l _ r => Balanced l ∧ Balanced r ∧ GoodSize (size l) (size r)

def bank (l r : ℕ) := 6*((l-r-1)+(r-l-1))
def potential : SearchTree.Tree α → ℕ
  | empty => 0
  | node l _ r => potential l + potential r + bank (size l) (size r)

theorem sizes (l r : SearchTree.Tree α) (x : α) : size (node l x r) = size l + size r + 1 := by
  simp [size,values]; omega

theorem funded (l r : ℕ) (bad : ¬ GoodSize l r) : 2*(l+r+1) ≤ bank l r := by
  unfold bank; unfold GoodSize at bad; omega

theorem balanced (xs : List α) :
    Balanced (balance xs).value ∧ potential (balance xs).value = 0 := by
  induction xs using balance.induct with
  | case1 => simp [balance,Measured.pure,Balanced,potential]
  | case2 x xs i a b =>
    have sl : size (balance ((x::xs).take i)).value = i := by
      rw [size,(balance_spec _).1,List.length_take]
      unfold i; omega
    have sr : size (balance ((x::xs).drop (i+1))).value = (x::xs).length-(i+1) := by
      rw [size,(balance_spec _).1,List.length_drop]
    rw [balance]
    dsimp only
    rw [Balanced,potential,sl,sr,a.2,b.2]
    refine ⟨⟨a.1,b.1,?_⟩,?_⟩
    · unfold GoodSize i; omega
    · unfold bank i; omega

theorem cube (x t : ℕ) (h : 4*x ≤ 3*t) : 2*x^3 ≤ t^3 := by
  have e := Nat.pow_le_pow_left h 3
  rw [mul_pow,mul_pow] at e
  omega

theorem height_bound (t : SearchTree.Tree α) (h : Balanced t) :
    height t ≤ 3 * Nat.clog 2 (size t+1) := by
  have p : 2^height t ≤ (size t+1)^3 := by
    induction t with
    | empty => exact le_rfl
    | node l x r il ir =>
      obtain ⟨a,b,z⟩ := h
      unfold GoodSize at z
      rw [height,pow_succ',sizes]
      rcases le_total (height l) (height r) with w|w
      · rw [max_eq_right w]
        exact (Nat.mul_le_mul_left 2 (ir b)).trans (cube _ _ (by omega))
      · rw [max_eq_left w]
        exact (Nat.mul_le_mul_left 2 (il a)).trans (cube _ _ (by omega))
  have q := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) (size t+1)) 3
  rw [← pow_mul,Nat.mul_comm] at q
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (p.trans q)

structure Result (α : Type) where
  tree : SearchTree.Tree α
  cost : ℕ

def fix (l : SearchTree.Tree α) (x : α) (r : SearchTree.Tree α) (c : ℕ) : Result α :=
  if GoodSize (size l) (size r) then ⟨node l x r,c+1⟩
  else
    let y := balance (values (node l x r))
    ⟨y.value,c+1+size (node l x r)+y.cost⟩

theorem restore {l r : SearchTree.Tree α} (x : α) (c : ℕ) (a : Balanced l) (b : Balanced r) :
    let y := fix l x r c
    Balanced y.tree ∧ values y.tree = values (node l x r) ∧
      y.cost + potential y.tree ≤ c+1 + potential (node l x r) := by
  unfold fix
  split
  next h => exact ⟨⟨a,b,h⟩,rfl,le_rfl⟩
  next h =>
    obtain ⟨v,w,_⟩ := balance_spec (values (node l x r))
    obtain ⟨q,z⟩ := balanced (values (node l x r))
    refine ⟨q,v,?_⟩
    dsimp only
    rw [z,w,potential]
    have := funded _ _ h
    change c + 1 + size (node l x r) + size (node l x r) + 0 ≤ _
    rw [sizes]
    omega


def pop : SearchTree.Tree α → Option α × Result α
  | empty => (none,⟨empty,0⟩)
  | node empty x r => (some x,⟨r,1⟩)
  | node (node l a t) x r =>
    let z := pop (node l a t)
    (z.1,fix z.2.tree x r z.2.cost)

theorem pops (t : SearchTree.Tree α) (ok : Balanced t) :
    let (v,z) := pop t
    v.toList ++ values z.tree = values t ∧ Balanced z.tree ∧
      z.cost + potential z.tree ≤ 7*height t + potential t := by
  induction t using pop.induct with
  | case1 => simp [pop,values,Balanced,potential,height]
  | case2 x r =>
    simp only [pop,Option.toList_some,List.singleton_append,values,List.nil_append,
      height,potential]
    exact ⟨trivial,ok.2.1,by omega⟩
  | case3 l a t x r ih =>
    let u := node l a t
    let z := pop u
    obtain ⟨v,h,c⟩ := ih ok.1
    obtain ⟨b,w,d⟩ := restore x z.2.cost h ok.2.1
    have j : size z.2.tree ≤ size u ∧ size u ≤ size z.2.tree+1 := by
      have m := congrArg List.length v
      rw [List.length_append] at m
      change z.1.toList.length + size z.2.tree = size u at m
      have e : z.1.toList.length ≤ 1 := by cases z.1 <;> simp
      omega
    have e : bank (size z.2.tree) (size r) ≤ bank (size u) (size r) + 6 := by
      unfold bank; omega
    rw [pop]
    dsimp only
    refine ⟨?_,b,?_⟩
    · change z.1.toList ++ values (fix z.2.tree x r z.2.cost).tree = values (node u x r)
      rw [w,values,values,← List.append_assoc,v]
    · change z.2.cost + potential z.2.tree ≤ 7*height u + potential u at c
      rw [potential] at d
      change (fix z.2.tree x r z.2.cost).cost + _ ≤ 7*height (node u x r) + potential (node u x r)
      rw [height,potential]
      change (fix z.2.tree x r z.2.cost).cost + potential (fix z.2.tree x r z.2.cost).tree ≤ _
      unfold z u at *
      omega

def removeRoot (l r : SearchTree.Tree α) :=
  let z := pop r
  match z.1 with
  | none => (⟨l,1⟩ : Result α)
  | some x => fix l x z.2.tree z.2.cost

theorem remove_spec (l r : SearchTree.Tree α) (a : Balanced l) (b : Balanced r) :
    let z := removeRoot l r
    values z.tree = values l ++ values r ∧ Balanced z.tree ∧
    z.cost + potential z.tree ≤ 7*(height r+1) + potential l + potential r +
      bank (size l) (size r) := by
  obtain ⟨e,h,c⟩ := pops r b
  rw [removeRoot]
  dsimp only
  cases u : (pop r).1 with
  | none =>
    simp only [u,Option.toList_none,List.nil_append] at e
    have m : r = empty := by
      cases r with
      | empty => rfl
      | node l x r =>
        have w : ∀ t : SearchTree.Tree α, (pop (node t x r)).1 ≠ none := by
          intro t
          suffices ∀ t : SearchTree.Tree α, t ≠ empty → (pop t).1 ≠ none from
            this (node t x r) (by simp)
          intro t
          induction t using pop.induct with
          | case1 => simp
          | case2 => simp [pop]
          | case3 l a t x r ih => rw [pop]; exact fun _ => ih (by simp)
        exact (w l u).elim
    subst r
    simp only [values,List.append_nil]
    exact ⟨trivial,a,by omega⟩
  | some x =>
    simp only [u,Option.toList_some,List.singleton_append] at e
    obtain ⟨p,v,w⟩ := restore x (pop r).2.cost a h
    refine ⟨?_,p,?_⟩
    · rw [v,values,e]
    · have s : size (pop r).2.tree + 1 = size r := by
        rw [size,size,← e,List.length_cons]
      have g : bank (size l) (size (pop r).2.tree) ≤ bank (size l) (size r)+6 := by
        unfold bank; omega
      rw [potential] at w
      dsimp only
      omega


variable [LinearOrder α]

def edit (ins : Bool) (a : α) : SearchTree.Tree α → Result α
  | empty => if ins then ⟨node empty a empty,1⟩ else ⟨empty,0⟩
  | node l x r =>
    if a<x then
      let y := edit ins a l
      fix y.tree x r y.cost
    else if x<a then
      let y := edit ins a r
      fix l x y.tree y.cost
    else if ins then ⟨node l x r,1⟩ else removeRoot l r

def plain (ins : Bool) (a : α) (t : SearchTree.Tree α) :=
  if ins then (put a t).value else (erase a t).value

theorem plain_step (ins : Bool) (a x : α) (l r : SearchTree.Tree α) :
    values (plain ins a (node l x r)) =
      if a<x then values (plain ins a l) ++ x::values r
      else if x<a then values l ++ x::values (plain ins a r)
      else if ins then values (node l x r) else values l ++ values r := by
  cases ins
  · simp only [plain,Bool.false_eq_true,ite_false,erase.eq_2,Measured.bind]
    by_cases e : a<x
    · simp [e,Measured.map,values]
    by_cases f : x<a
    · simp [e,f,Measured.map,values]
    simp only [e,f,ite_false,Measured.map]
    have h := (popMin_spec r).2.1
    have g := (popMin_spec r).2.2.1
    cases z : (popMin r).value.1 with
    | none =>
      have := g.mp z
      subst r
      simp [values]
    | some u =>
      simp only [z,Option.toList_some,List.singleton_append] at h
      cases m : (popMin r).value with
      | mk v y =>
        simp only [m] at z h
        subst v
        simp [values,h]
  · simp only [plain,ite_true,put.eq_2,Measured.bind]
    split_ifs <;> simp [Measured.map,Measured.pure,values]

theorem amortized (ins : Bool) (a : α) (t : SearchTree.Tree α) (h : Balanced t) :
    let z := edit ins a t
    Balanced z.tree ∧ values z.tree = values (plain ins a t) ∧
    size z.tree ≤ size t+1 ∧ size t ≤ size z.tree+1 ∧
      z.cost + potential z.tree ≤ 7*height t + 1 + potential t := by
  induction t with
  | empty =>
    cases ins <;> simp [edit,plain,put,erase,Measured.pure,Balanced,GoodSize,
      potential,height,bank,size,values]
  | node l x r ihl ihr =>
    obtain ⟨bl,br,g⟩ := h
    rw [edit]
    dsimp only
    rw [plain_step]
    by_cases p : a<x
    · rw [ite_eq_left p,ite_eq_left p]
      obtain ⟨b,e,m,k,u⟩ := ihl bl
      obtain ⟨z,v,c⟩ := restore x (edit ins a l).cost b br
      have s := congrArg List.length v
      change size _ = size _ at s
      rw [sizes] at s
      have q : bank (size (edit ins a l).tree) (size r) ≤ bank (size l) (size r)+6 := by
        unfold bank; omega
      rw [potential] at c
      refine ⟨z,by rw [v,values,e],?_⟩
      rw [sizes,height,potential]
      omega
    rw [ite_eq_right p,ite_eq_right p]
    by_cases q : x<a
    · rw [ite_eq_left q,ite_eq_left q]
      obtain ⟨b,e,m,k,u⟩ := ihr br
      obtain ⟨z,v,c⟩ := restore x (edit ins a r).cost bl b
      have s := congrArg List.length v
      change size _ = size _ at s
      rw [sizes] at s
      have w : bank (size l) (size (edit ins a r).tree) ≤ bank (size l) (size r)+6 := by
        unfold bank; omega
      rw [potential] at c
      refine ⟨z,by rw [v,values,e],?_⟩
      rw [sizes,height,potential]
      omega
    rw [ite_eq_right q,ite_eq_right q]
    split
    · exact ⟨⟨bl,br,g⟩,rfl,by dsimp only; omega⟩
    · obtain ⟨e,b,u⟩ := remove_spec l r bl br
      have s : size (removeRoot l r).tree = size l + size r := by simp [size,e]
      refine ⟨b,e,?_⟩
      rw [sizes,height,potential]; omega

theorem update (ins : Bool) (a : α) (t : SearchTree.Tree α) (ok : Valid t) (h : Balanced t) :
    let z := edit ins a t
    Valid z.tree ∧ Balanced z.tree ∧
      (∀ y, y ∈ values z.tree ↔
        if ins then y=a ∨ y ∈ values t else y≠a ∧ y ∈ values t) ∧
      z.cost + potential z.tree ≤ 21*Nat.clog 2 (size t+1) + 1 + potential t := by
  obtain ⟨b,e,_,_,c⟩ := amortized ins a t h
  have v := height_bound t h
  refine ⟨?_,b,?_,by omega⟩
  · rw [Valid,e]
    cases ins
    · exact (erase_spec _ _ ok).2.1
    · exact (put_spec _ _ ok).2.1
  · intro y
    rw [e]
    cases ins
    · exact (erase_spec _ _ ok).2.2.2 y
    · exact (put_spec _ _ ok).2.2.2 y

theorem lookup (a : α) (t : SearchTree.Tree α) (ok : Valid t) (h : Balanced t) :
    (search a t).Ensures (3*Nat.clog 2 (size t+1)) (fun b => b=true ↔ a ∈ values t) :=
  ⟨(search_spec a t ok).1.trans (height_bound t h),(search_spec a t ok).2⟩

end AlgorithmAnalysis.Rebuild
