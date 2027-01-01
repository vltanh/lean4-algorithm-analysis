module
public import AlgorithmAnalysis.DynamicProgramming.Grid
public import Mathlib.Data.List.Forall2
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Log

@[expose] public section
/-! Linear-space LCS reconstruction. The DP cells store lengths. The
split search reads two arrays. Input subranges are read-only views and
the two child calls run sequentially, after discarding the score rows. -/
namespace AlgorithmAnalysis.Hirschberg
open Grid
variable {α : Type}

def Common (u x y : List α) := u.Sublist x ∧ u.Sublist y
def Best (x y : List α) (k : ℕ) :=
  (∃ w, Common w x y ∧ w.length = k) ∧ ∀ w, Common w x y → w.length ≤ k

theorem merge {x y u v : List α} {k l : ℕ} (a : Best x y k) (b : Best u v l) :
    ∃ w, Common w (x++u) (y++v) ∧ w.length = k+l := by
  obtain ⟨p,⟨px,py⟩,rfl⟩ := a.1
  obtain ⟨q,⟨qu,qv⟩,rfl⟩ := b.1
  exact ⟨p++q,⟨px.append qu,py.append qv⟩,List.length_append⟩

theorem rev {x y : List α} {k : ℕ} (a : Best x.reverse y.reverse k) : Best x y k := by
  obtain ⟨p,⟨px,py⟩,u⟩ := a.1
  refine ⟨⟨p.reverse,⟨?_,?_⟩,by simpa using u⟩,fun w h => ?_⟩
  · simpa using px.reverse
  · simpa using py.reverse
  simpa using a.2 w.reverse ⟨h.1.reverse,h.2.reverse⟩

variable [DecidableEq α]

def rule : Rule α α ℕ := ⟨fun _ => 0,fun _ => 0,fun a b u v w =>
  if a=b then max (w+1) (max u v) else max u v⟩

theorem cell (a : α) (x : List α) (b : α) (y : List α) (i j k : ℕ)
    (u : Best x (b::y) i) (v : Best (a::x) y j) (z : Best x y k) :
    Best (a::x) (b::y) (rule.combine a b i j k) := by
  simp only [rule]
  constructor
  · obtain ⟨p,⟨px,py⟩,e⟩ := u.1
    obtain ⟨q,⟨qx,qy⟩,d⟩ := v.1
    obtain ⟨r,⟨rx,ry⟩,f⟩ := z.1
    have m : ∃ w, Common w (a::x) (b::y) ∧ w.length = max i j := by
      rcases le_total i j with h|h
      · exact ⟨q,⟨qx,qy.cons _⟩,by omega⟩
      exact ⟨p,⟨px.cons _,py⟩,by omega⟩
    split
    · next h =>
      subst b
      by_cases g : k+1 ≤ max i j
      · rw [max_eq_right g]; exact m
      exact ⟨a::r,⟨rx.cons_cons _,ry.cons_cons _⟩,by simp; omega⟩
    · exact m
  · rintro w ⟨px,py⟩
    rcases List.sublist_cons_iff.mp px with p|⟨r,rfl,h⟩
    · have := u.2 _ ⟨p,py⟩
      split <;> omega
    rcases List.sublist_cons_iff.mp py with p|⟨l,e,d⟩
    · have := v.2 _ ⟨px,p⟩
      split <;> omega
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have := z.2 _ ⟨h,d⟩
    simp; omega

theorem scores (x y : List α) :
    (table rule y x).cost = x.length*y.length ∧
      List.Forall₂ (Best x) y.tails (table rule y x).value := by
  refine table_spec rule Best ?_ ?_ cell y x
  · exact fun y => ⟨⟨[],⟨.refl _,List.nil_sublist _⟩,rfl⟩,fun _ h => h.1.length_le⟩
  exact fun _ _ => ⟨⟨[],⟨List.nil_sublist _,.refl _⟩,rfl⟩,fun _ h => h.2.length_le⟩

def read (xs : Array ℕ) (i : ℕ) := xs[i]?.getD 0

theorem lookup (x y : List α) (i : ℕ) (h : i ≤ y.length) :
    Best x (y.drop i) (read (table rule y x).value.toArray i) := by
  have p := (scores x y).2
  have a : i < y.tails.length := by simp; omega
  have b := a.trans_eq p.length_eq
  have e := p.get a b
  simpa [read,List.getElem?_eq_getElem b,List.getElem_tails] using e

def best (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => let j := best f i; if f j < f (i+1) then i+1 else j

theorem argmax (f : ℕ → ℕ) (n : ℕ) :
    best f n ≤ n ∧ ∀ i ≤ n, f i ≤ f (best f n) := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [best]
    dsimp only
    constructor
    · split <;> omega
    intro i h
    by_cases e : i ≤ n
    · have := ih.2 i e; split <;> omega
    have : i=n+1 := by omega
    subst i; split <;> omega

def divide (x u y : List α) : ℕ × ℕ :=
  let l := table rule y.reverse x.reverse
  let r := table rule y u
  let a := l.value.toArray
  let b := r.value.toArray
  let n := y.length
  (best (fun i => read a (n-i) + read b i) n,l.cost+r.cost+n)


theorem crossing (x u y : List α) :
    let q := divide x u y
    q.1 ≤ y.length ∧ q.2 = (x.length+u.length)*y.length+y.length ∧
      ∃ a b, Best x (y.take q.1) a ∧ Best u (y.drop q.1) b ∧ Best (x++u) y (a+b) := by
  let l := fun i => read (table rule y.reverse x.reverse).value.toArray (y.length-i)
  let r := fun i => read (table rule y u).value.toArray i
  let f := fun i => l i + r i
  let j := best f y.length
  obtain ⟨h,g⟩ := argmax f y.length
  have L (i) (p : i ≤ y.length) : Best x (y.take i) (l i) := by
    apply rev
    rw [List.reverse_take]
    exact lookup _ _ _ (by simp)
  have R (i) (p : i ≤ y.length) : Best u (y.drop i) (r i) := lookup u y i p
  refine ⟨h,?_,l j,r j,L _ h,R _ h,?_,?_⟩
  · simp [divide,(scores _ _).1,Nat.add_mul]
  · have v := merge (L _ h) (R _ h)
    rwa [List.take_append_drop] at v
  · rintro w ⟨wx,wy⟩
    obtain ⟨p,q,rfl,hp,hq⟩ := List.sublist_append_iff.mp wx
    obtain ⟨a,b,t,pa,qb⟩ := List.append_sublist_iff.mp wy
    have e : a.length ≤ y.length := by simp [t]
    have w1 := (L _ e).2 p ⟨hp,by simpa [t] using pa⟩
    have w2 := (R _ e).2 q ⟨hq,by simpa [t] using qb⟩
    rw [List.length_append]
    exact (Nat.add_le_add w1 w2).trans (g _ e)

def Opt (w x y : List α) := Common w x y ∧ ∀ p, Common p x y → p.length ≤ w.length

omit [DecidableEq α] in
theorem unique {w x y : List α} {k : ℕ} (h : Opt w x y) (p : Best x y k) :
    w.length = k := by
  obtain ⟨u,m,rfl⟩ := p.1
  exact le_antisymm (p.2 w h.1) (h.2 u m)

theorem combine {x u y z w : List α}
    (l : Opt z x (y.take (divide x u y).1)) (r : Opt w u (y.drop (divide x u y).1)) :
    Opt (z++w) (x++u) y := by
  obtain ⟨_,_,a,b,p,q,h⟩ := crossing x u y
  refine ⟨⟨l.1.1.append r.1.1,?_⟩,fun v c => ?_⟩
  · simpa using l.1.2.append r.1.2
  rw [List.length_append,unique l p,unique r q]
  exact h.2 v c

structure Result (α : Type) where
  out : List α
  work : ℕ
  rows : ℕ
  frames : ℕ

/-- Three row buffers suffice during a split (saved left scores,
previous row and current row). The returned values record peak slots
and live recursive frames, excluding inputs and output. -/
def solveLCS (x y : List α) : Result α :=
  if e : x.length ≤ 1 ∨ y.length = 0 then
    let b := lcs x y
    ⟨b.value,b.cost,2*(y.length+1),1⟩
  else
    let i := x.length/2
    let u := x.take i
    let v := x.drop i
    let q := divide u v y
    let l := solveLCS u (y.take q.1)
    let r := solveLCS v (y.drop q.1)
    ⟨l.out++r.out,q.2+l.work+r.work,max (3*(y.length+1)) (max l.rows r.rows),
      1+max l.frames r.frames⟩
termination_by x.length
decreasing_by all_goals simp; omega

omit [DecidableEq α] in
theorem area (m n a b : ℕ) (h : 1 < m) (e : a+b=n) :
    m*n+n + 4*(m/2)*a + 4*(m-m/2)*b ≤ 4*m*n := by
  have l : 4*(m/2)+m+1 ≤ 4*m := by omega
  have r : 4*(m-m/2)+m+1 ≤ 4*m := by omega
  have u := Nat.mul_le_mul_right a l
  have v := Nat.mul_le_mul_right b r
  rw [← e]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at *
  omega


theorem small_frame (x y : List α) (h : x.length ≤ 1 ∨ y.length = 0) :
    let q := solveLCS x y
    Opt q.out x y ∧ q.work ≤ 4*x.length*y.length ∧
      q.rows ≤ 3*(y.length+1) ∧ q.frames = 1 := by
  obtain ⟨c,a,b,p⟩ := lcs_spec x y
  rw [solveLCS,dite_eq_left h]
  dsimp only
  rw [c,Nat.mul_assoc]
  exact ⟨⟨⟨a,b⟩,fun w h => p w h.1 h.2⟩,by omega,by omega,rfl⟩

theorem bounded (x y : List α) (d : ℕ) (h : x.length ≤ 2^d) :
    let q := solveLCS x y
    Opt q.out x y ∧ q.work ≤ 4*x.length*y.length ∧
      q.rows ≤ 3*(y.length+1) ∧ q.frames ≤ d+1 := by
  induction d generalizing x y with
  | zero =>
    obtain ⟨a,b,c,e⟩ := small_frame x y (.inl h)
    exact ⟨a,b,c,e.le⟩
  | succ d ih =>
    by_cases e : x.length ≤ 1 ∨ y.length = 0
    · obtain ⟨a,b,c,f⟩ := small_frame x y e
      exact ⟨a,b,c,by omega⟩
    rw [pow_succ] at h
    let i := x.length/2
    let u := x.take i
    let v := x.drop i
    let j := (divide u v y).1
    have lu : u.length = x.length/2 := by simp [u,i]; omega
    have lv : v.length = x.length-x.length/2 := by simp [v,i]
    obtain ⟨ol,wl,rl,fl⟩ := ih u (y.take j) (by omega)
    obtain ⟨or',wr,rr,fr⟩ := ih v (y.drop j) (by omega)
    have cost := (crossing u v y).2.1
    have tot : u.length + v.length = x.length := by omega
    rw [tot] at cost
    have lo : (y.take j).length + (y.drop j).length = y.length := by simp; omega
    have work := area x.length y.length _ _ (by omega) lo
    rw [lu] at wl
    rw [lv] at wr
    rw [solveLCS,dite_eq_right e]
    dsimp only
    refine ⟨?_,?_,?_,?_⟩
    · have z := combine (x:=u) (u:=v) (y:=y) ol or'
      rw [show u++v = x from List.take_append_drop _ _] at z
      exact z
    · exact (show (divide u v y).2 + (solveLCS u (y.take j)).work +
          (solveLCS v (y.drop j)).work ≤ 4*x.length*y.length by omega)
    · change max _ (max (solveLCS u (y.take j)).rows (solveLCS v (y.drop j)).rows) ≤ _
      omega
    · change 1 + max (solveLCS u (y.take j)).frames (solveLCS v (y.drop j)).frames ≤ _
      omega

theorem reconstruct (x y : List α) :
    let q := solveLCS x y
    Opt q.out x y ∧ q.work ≤ 4*x.length*y.length ∧
      q.rows ≤ 3*(y.length+1) ∧ q.frames ≤ Nat.clog 2 x.length+1 :=
  bounded x y _ (Nat.le_pow_clog (by decide : 1<2) _)

end AlgorithmAnalysis.Hirschberg
