module
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-! Fibonacci heap structural events. The root's children are
listed in link order. Marks belong to incoming edges. Cutting a
known edge is a splice with a handle, independent of its position. -/
@[expose] public section
namespace AlgorithmAnalysis.FibHeap

inductive Tree
  | tip
  | add (old child : Tree) (mark : Bool)
open AlgorithmAnalysis.FibHeap.Tree
abbrev Heap := List Tree

def rank : Tree → ℕ
  | tip => 0
  | add t _ _ => rank t+1

def size : Tree → ℕ
  | tip => 1
  | add t c _ => size t+size c

def marks : Tree → ℕ
  | tip => 0
  | add t c b => marks t + marks c + b.toNat

def Valid : Tree → Prop
  | tip => True
  | add t c b => Valid t ∧ Valid c ∧ rank t ≤ rank c + b.toNat

def mass (l : Heap) := (l.map size).sum
def count (l : Heap) := (l.map marks).sum
def bank (l : Heap) := 2*l.length+4*count l
def Good (l : Heap) := ∀ t ∈ l, Valid t

variable {t u v x y : Tree} {m : Bool} {h p q : Heap} {k : ℕ}

theorem weight (a : Valid t) : Nat.fib (rank t + 2) ≤ size t := by
  induction t with
  | tip => decide
  | add t c b ih jh =>
    obtain ⟨d,e,l⟩ := a
    have z : rank t + 1 ≤ rank c + 2 := by cases b <;> simp_all; omega
    rw [rank,Nat.fib_add_two,size,add_comm (size t)]
    exact Nat.add_le_add ((Nat.fib_mono z).trans (jh e)) (ih d)

theorem growth (n : ℕ) : 2^n ≤ Nat.fib (2*n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ 2 n,Nat.fib_add_two]
    have := Nat.fib_le_fib_succ (n:=2*n+2)
    omega

theorem degree (a : Valid t) : rank t ≤ 2*Nat.log 2 (size t)+1 := by
  have h := ((growth (rank t/2)).trans (Nat.fib_mono
    (show 2*(rank t/2)+2 ≤ rank t+2 by omega))).trans (weight a)
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  omega

inductive Remove : Tree → Tree → Bool → Tree → Prop
  | here {t x : Tree} {m : Bool} : Remove (add t x m) x m t
  | there {t x u y : Tree} {m b : Bool} (a : Remove t x m u) : Remove (add t y b) x m (add u y b)

theorem detach (a : Remove t x m u) (g : Valid t) :
    Valid u ∧ Valid x ∧ rank u+1=rank t ∧ size t=size u+size x ∧
    marks t=marks u+marks x+m.toNat := by
  induction a with
  | here => exact ⟨g.1,g.2.1,rfl,rfl,rfl⟩
  | there _ ih =>
    obtain ⟨l,r,b⟩ := g
    obtain ⟨i,j,f,d,w⟩ := ih l
    simp only [Valid,rank,size,marks]
    exact ⟨⟨i,r,by omega⟩,j,by omega,by omega,by omega⟩

/-- Put the changed child back in its original place with the new mark. -/
inductive Replace (x y : Tree) (b c : Bool) : Tree → Tree → Prop
  | here {t : Tree} : Replace x y b c (add t x b) (add t y c)
  | there {t u v : Tree} {m : Bool} (a : Replace x y b c t u) : Replace x y b c (add t v m) (add u v m)

theorem repair {b c : Bool} (a : Replace x y b c t u) (g : Valid t) (z : Valid y)
    (l : rank x + b.toNat ≤ rank y + c.toNat) :
    Valid x ∧ Valid u ∧ rank t=rank u ∧ size t + size y = size u + size x ∧
      marks t + marks y + c.toNat = marks u + marks x + b.toNat := by
  induction a with
  | here =>
    obtain ⟨i,j,f⟩ := g
    simp only [Valid,size,marks,rank]
    exact ⟨j,⟨i,z,f.trans l⟩,trivial,by omega,by omega⟩
  | there _ ih =>
    obtain ⟨i,j,f⟩ := g
    obtain ⟨d,e,r,o,w⟩ := ih i
    simp only [Valid,size,marks,rank]
    exact ⟨d,⟨e,j,by omega⟩,by omega,by omega,by omega⟩

/-- A loss at the root, possibly caused by cutting a marked child. -/
inductive Loss : Tree → Tree → Heap → ℕ → Prop
  | first {t x u : Tree} {m : Bool} (a : Remove t x m u) : Loss t u [x] 1
  | next {t x u y : Tree} {p : Heap} {k : ℕ} (a : Remove t x true u) (b : Loss x y p k) : Loss t u (y::p) (k+1)

theorem cascade (a : Loss t u p k) (g : Valid t) :
    Valid u ∧ Good p ∧ rank u+1=rank t ∧ size t=size u+mass p ∧
      p.length=k ∧ marks u+count p+k ≤ marks t+1 := by
  induction a with
  | first a =>
    obtain ⟨i,j,l,d,e⟩ := detach a g
    exact ⟨i,by simp [Good,j],l,by simp [mass,d],rfl,by simp [count]; omega⟩
  | next a _ ih =>
    obtain ⟨i,j,l,d,e⟩ := detach a g
    obtain ⟨b,c,_,f,o,w⟩ := ih j
    simp only [mass,count,List.map_cons,List.sum_cons,List.length_cons,Bool.toNat_true] at *
    exact ⟨i,by simp [Good,b]; exact c,l,by omega,by omega,by omega⟩

inductive Change : Tree → Tree → Heap → ℕ → Prop
  | stop {x y t u : Tree} {p : Heap} {k : ℕ} (a : Replace x y false true t u) (b : Loss x y p k) : Change t u p k
  | outer {x y t u : Tree} {m : Bool} {p : Heap} {k : ℕ} (a : Replace x y m m t u) (b : Change x y p k) : Change t u p k

theorem contains {b c : Bool} (a : Replace x y b c t u) (g : Valid t) : Valid x := by
  induction a with
  | here => exact g.2.1
  | there _ ih => exact ih g.1

theorem stopped (a : Change t u p k) (g : Valid t) :
    Valid u ∧ Good p ∧ rank u=rank t ∧ size t=size u+mass p ∧
      p.length=k ∧ marks u+count p+k ≤ marks t+2 := by
  induction a with
  | stop a b =>
    obtain ⟨z,c,r,d,w,e⟩ := cascade b (contains a g)
    obtain ⟨_,i,j,f,l⟩ := repair a g z (by simp; omega)
    simp only [Bool.toNat_true,Bool.toNat_false] at l
    exact ⟨i,c,j.symm,by omega,w,by omega⟩
  | outer a _ ih =>
    obtain ⟨z,c,r,d,w,e⟩ := ih (contains a g)
    obtain ⟨_,i,j,f,l⟩ := repair a g z (by omega)
    exact ⟨i,c,j.symm,by omega,w,by omega⟩

theorem decrease (a : Loss t u p k ∨ Change t u p k) (g : Good (t::h)) :
    Good (u::p++h) ∧ mass (u::p++h)=mass (t::h) ∧
    (k+1)+bank (u::p++h) ≤ bank (t::h)+9 := by
  have z : Valid t := g _ (by simp)
  have e : Good h := fun y b => g y (by simp [b])
  rcases a with b|b
  · obtain ⟨i,j,_,f,d,c⟩ := cascade b z
    simp only [Good,mass,bank,count,List.cons_append,List.length_cons,List.length_append,
      List.map_append,List.map_cons,List.sum_cons,List.sum_append] at *
    exact ⟨by simp; grind,by omega,by omega⟩
  · obtain ⟨i,j,_,f,d,c⟩ := stopped b z
    simp only [Good,mass,bank,count,List.cons_append,List.length_cons,List.length_append,
      List.map_append,List.map_cons,List.sum_cons,List.sum_append] at *
    exact ⟨by simp; grind,by omega,by omega⟩

theorem insert (h : Heap) : 1+bank (tip::h)=bank h+3 := by
  simp [bank,count,marks]; omega

def Ordered (p : Heap) := p.Pairwise (fun x y => rank x < rank y)
def Above (b : ℕ) (p : Heap) := ∀ x ∈ p, b ≤ rank x

/-- The smaller key is made parent. Both orientations have the same rank. -/
def combine (wins : Tree → Tree → Bool) (x y : Tree) :=
  if wins x y then add x y false else add y x false

def place (wins : Tree → Tree → Bool) (x : Tree) : Heap → Heap × ℕ
  | [] => ([x],0)
  | y::ys =>
    if rank x < rank y then (x::y::ys,0)
    else if rank x = rank y then
      let a := place wins (combine wins x y) ys
      (a.1,a.2+1)
    else
      let a := place wins x ys
      (y::a.1,a.2)

variable (wins : Tree → Tree → Bool)

theorem linked (a : Valid x) (b : Valid y) (e : rank x=rank y) :
    let z := combine wins x y
    Valid z ∧ rank z = rank x+1 ∧ size z=size x+size y ∧ marks z=marks x+marks y := by
  unfold combine
  split <;> simp [Valid,rank,size,marks,a,b,e,Nat.add_comm]

theorem good_cons : Good (x::h) ↔ Valid x ∧ Good h := by simp [Good]
theorem high : Above k (x::h) ↔ k ≤ rank x ∧ Above k h := by simp [Above]
theorem ordered_cons : Ordered (x::h) ↔ Above (rank x+1) h ∧ Ordered h := by
  simp [Ordered,Above,List.pairwise_cons,Nat.succ_le_iff]

theorem high_mono (j : ℕ) (l : j ≤ k) (a : Above k p) : Above j p :=
  fun _ m => l.trans (a _ m)

theorem carry (a : Valid x) (b : Good h) (o : Ordered h) (r : k ≤ rank x) (l : Above k h) :
    let z := place wins x h
    Good z.1 ∧ Ordered z.1 ∧ Above k z.1 ∧ mass z.1=size x+mass h ∧
      count z.1=marks x+count h ∧ z.1.length+z.2=h.length+1 := by
  induction h generalizing x k with
  | nil => simp [place,Good,Ordered,Above,mass,count,a,r]
  | cons y h ih =>
    have ⟨v,g⟩ := good_cons.mp b
    have ⟨f,w⟩ := ordered_cons.mp o
    have ⟨d,n⟩ := high.mp l
    rw [place]
    split
    · next e =>
      exact ⟨good_cons.mpr ⟨a,b⟩, ordered_cons.mpr
        ⟨high.mpr ⟨e,high_mono _ (by omega) f⟩,o⟩,high.mpr ⟨r,l⟩,rfl,rfl,rfl⟩
    split
    · next e =>
      obtain ⟨i,j,s,m⟩ := linked wins a v e
      obtain ⟨c,z,t,u,q,p⟩ := ih i g w (by omega : k ≤ _) n
      simp only [mass,count,List.map_cons,List.sum_cons,List.length_cons] at *
      exact ⟨c,z,t,by omega,by omega,by omega⟩
    · obtain ⟨c,z,t,u,q,p⟩ := ih a g w (by omega) f
      simp only [mass,count,List.map_cons,List.sum_cons,List.length_cons] at *
      exact ⟨good_cons.mpr ⟨v,c⟩,ordered_cons.mpr ⟨t,z⟩,
        high.mpr ⟨d,high_mono k (by omega) t⟩,by omega,by omega,by omega⟩

def consolidate : Heap → Heap × ℕ
  | [] => ([],0)
  | x::xs =>
    let a := consolidate xs
    let b := place wins x a.1
    (b.1,b.2+a.2)

theorem fold (g : Good h) :
    let z := consolidate wins h
    Good z.1 ∧ Ordered z.1 ∧ mass z.1=mass h ∧ count z.1=count h ∧
    z.1.length+z.2=h.length := by
  induction h with
  | nil => simp [consolidate,Good,Ordered]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := good_cons.mp g
    obtain ⟨v,o,m,c,l⟩ := ih b
    obtain ⟨d,u,_,j,k,p⟩ := carry wins a v o (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    rw [consolidate]
    simp only [mass,count,List.map_cons,List.sum_cons,List.length_cons] at *
    exact ⟨d,u,by omega,by omega,by omega⟩

def children : Tree → Heap
  | tip => []
  | add t c _ => c::children t

theorem promote (a : Valid t) :
    Good (children t) ∧ (children t).length=rank t ∧
    mass (children t)+1=size t ∧ count (children t) ≤ marks t := by
  induction t with
  | tip => simp [Good,children,rank,mass,count,size,marks]
  | add t c b ih _ =>
    obtain ⟨g,m,d,l⟩ := ih a.1
    simp only [children,rank,size,marks,List.length_cons,mass,count,List.map_cons,List.sum_cons] at *
    exact ⟨good_cons.mpr ⟨a.2.1,g⟩,by omega,by omega,by omega⟩

def width (n : ℕ) := 2*Nat.log 2 n+2

theorem short (g : Good h) (o : Ordered h) (b : mass h ≤ k) : h.length ≤ width k := by
  have u : (h.map rank).Pairwise (· < ·) := List.pairwise_map.mpr o
  have z : (h.map rank).toFinset ⊆ Finset.range (width k) := by
    intro i a
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp a)
    obtain ⟨a,b',e⟩ := List.append_of_mem m
    have l : size x ≤ k := by
      rw [e] at b
      simp only [mass,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at b
      omega
    have := Nat.log_mono_right (b:=2) l
    have := degree (g x m)
    rw [Finset.mem_range,width]; omega
  simpa [List.toFinset_card_of_nodup u.nodup] using Finset.card_le_card z

/-- The distinguished root is the minimum. Charge its removal,
child promotions, the initial root visits, links, and the degree array. -/
def delete (t : Tree) (h : Heap) :=
  let l := children t ++ h
  let z := consolidate wins l
  (z.1,1+rank t+l.length+z.2+width (mass (t::h)))

theorem deletion (g : Good (t::h)) :
    let z := delete wins t h
    Good z.1 ∧ Ordered z.1 ∧ mass z.1 + 1 = mass (t::h) ∧
    z.2 + bank z.1 + 4 ≤ bank (t::h) + 5*width (mass (t::h)) := by
  obtain ⟨a,b⟩ := good_cons.mp g
  obtain ⟨v,d,e,l⟩ := promote a
  have ok : Good (children t++h) := by simp [Good] at *; grind
  obtain ⟨i,j,m,c,u⟩ := fold wins ok
  have z : mass (children t++h) + 1 = mass (t::h) := by
    simp only [mass,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at *
    omega
  have r := short i j (k:=mass (t::h)) (by omega)
  have w := degree a
  have q := Nat.log_mono_right (b:=2) (show size t ≤ mass (t::h) from Nat.le_add_right _ _)
  unfold delete
  refine ⟨i,j,by dsimp; omega,?_⟩
  simp only [width,bank,count,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    List.length_append,List.length_cons] at *
  omega

theorem expensive (n : ℕ) :
    Good (tip::List.replicate n tip) ∧ mass (tip::List.replicate n tip)=n+1 ∧
    n+1 ≤ (delete wins tip (List.replicate n tip)).2 ∧
    (delete wins tip (List.replicate n tip)).2 ≤ 4*n+5 := by
  have l := fold wins (h:=List.replicate n tip) (by simp [Good,Valid])
  have m : mass (tip::List.replicate n tip)=n+1 := by
    simp [mass,size,Nat.add_comm]
  have d := Nat.log_le_self 2 (n+1)
  refine ⟨by simp [Good,Valid],m,?_⟩
  simp only [delete,rank,children,List.nil_append,List.length_replicate,width,m] at *
  omega

end AlgorithmAnalysis.FibHeap
