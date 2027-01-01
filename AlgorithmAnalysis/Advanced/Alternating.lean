module
public import AlgorithmAnalysis.Advanced.AVL

@[expose] public section
/-! Amani--Lai--Tarjan deletion and reinsertion sequences. -/
namespace AlgorithmAnalysis.AVL
open AlgorithmAnalysis.AVL.Tree

/-- Insertion along an inorder gap. Our family never needs an insertion
rotation, as the unrotated result itself is valid at all descendants. -/
def put : Tree → ℕ → Tree
  | empty,_ => node empty empty
  | node l r,i =>
    if i ≤ size l then node (put l i) r else node l (put r (i-size l-1))

def index (s : Bool) (i : ℕ) (y : Tree) := if s then i else size y+1+i

variable {i k : ℕ} {x y : Tree}

theorem offset (s : Bool) (y : Tree) (h : i < size x) :
    index s i y < size (fork s x y) ∧
      erase (fork s x y) (index s i y) = fix s (erase x i) y := by
  cases s
  · have p : size x ≠ 0 := by omega
    simp [index,fork,erase,size,p,show ¬size y+1+i < size y by omega,
      show size y+1+i-size y-1=i by omega]
    omega
  simp [index,fork,erase,size,h]; omega

theorem fill (s : Bool) (y : Tree) (h : i ≤ size x) :
    put (fork s x y) (index s i y) = fork s (put x i) y := by
  cases s
  · simp [index,fork,put,show ¬size y+1+i ≤ size y by omega,
      show size y+1+i-size y-1=i by omega]
  simp [index,fork,put,h]

def perfect : ℕ → Tree
  | 0 => empty
  | j+1 => node (perfect j) (perfect j)

theorem full (k : ℕ) : Valid (perfect k) ∧ ht (perfect k) = k := by
  induction k with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih => simp [perfect,Valid,ht,ih]

inductive Hard : ℕ → Tree → Prop
  | leaf : Hard 0 (node empty empty)
  | branch {k : ℕ} {x m y : Tree} (s : Bool) :
      Hard k x → Valid m → ht m = 2*k → Hard k y →
      Hard (k+1) (fork s x (fork s m y))

theorem exists_hard (k : ℕ) : ∃ x, Hard k x := by
  induction k with
  | zero => exact ⟨_,.leaf⟩
  | succ k ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨_,.branch true h (full (2*k)).1 (full _).2 h⟩

theorem valid (h : Hard k x) :
    Valid x ∧ ht x = 2*k+1 ∧ 2^k ≤ size x := by
  induction h with
  | leaf => simp [Valid,size,ht]
  | branch s l m q r a b =>
    simp only [ok,high,counts,pow_succ]
    exact ⟨⟨a.1,⟨m,b.1,by omega,by omega⟩,by omega,by omega⟩,by omega,by omega⟩

theorem logs (h : Hard k x) : k ≤ Nat.log 2 (size x) ∧ Nat.log 2 (size x) ≤ 2*k := by
  obtain ⟨_,t,p⟩ := valid h
  have a (y : Tree) : size y < 2^ht y := by
    induction y with
    | empty => simp [size,ht]
    | node l r u v =>
      rw [size,ht,pow_succ]
      have := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (ht l) (ht r))
      have := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (ht l) (ht r))
      omega
  have u := a x
  rw [t] at u
  exact ⟨Nat.le_log_of_pow_le (by decide) p,Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) u)⟩

theorem cycle (h : Hard k x) :
    ∃ i < size x, (erase x i).rot=k ∧ ht (erase x i).t = 2*k ∧
      Hard k (put (erase x i).t i) := by
  induction h with
  | leaf => exact ⟨0,by decide,rfl,rfl,.leaf⟩
  | @branch k x m y s l v b r ih _ =>
    obtain ⟨i,p,a,u,g⟩ := ih
    obtain ⟨j,w,_⟩ := valid r
    have z := (charge (valid l).1 i p).2.1
    obtain ⟨t,e⟩ := offset s (fork s m y) p
    have q : fix s (erase x i) (fork s m y) = ⟨fork s (fork s (erase x i).t m) y,k+1⟩ := by
      simp only [fix,high,first,last]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),a]
    refine ⟨_,t,?_⟩
    rw [e,q]
    dsimp only
    refine ⟨rfl,by simp only [high]; omega,?_⟩
    have index_eq : index s i (fork s m y) = index s (index s i m) y := by
      unfold index
      rw [counts]
      split <;> omega
    have small : index s i m ≤ size (fork s (erase x i).t m) := by
      rw [counts]; unfold index; split <;> omega
    rw [index_eq,fill s y small,fill s m (by omega)]
    have change (x y : Tree) : fork s (fork s x m) y = fork (!s) y (fork (!s) m x) := by
      cases s <;> rfl
    rw [change]
    exact .branch _ r v b g


theorem put_size (x : Tree) (i : ℕ) : size (put x i) = size x+1 := by
  induction x generalizing i with
  | empty => rfl
  | node l r a b => rw [put]; split <;> simp [size,a,b] <;> omega

/-- Each pair deletes one rank and puts it back into the very same
gap. The valid unrotated insertion tree witnesses zero insert turns. -/
inductive Pairs (k : ℕ) : Tree → Tree → ℕ → Prop
  | stop {x : Tree} : Pairs k x x 0
  | next {i n : ℕ} {x y : Tree} : i < size x → Valid x →
      Valid (erase x i).t → (erase x i).rot = k → Valid (put (erase x i).t i) →
      Pairs k (put (erase x i).t i) y n → Pairs k x y (n+1)

theorem again (h : Hard k x) (m : ℕ) :
    ∃ y, Pairs k x y m ∧ Hard k y ∧ size y = size x := by
  induction m generalizing x with
  | zero => exact ⟨_,.stop,h,rfl⟩
  | succ n ih =>
    obtain ⟨i,u,r,_,g⟩ := cycle h
    obtain ⟨y,p,w,e⟩ := ih g
    obtain ⟨v,s,_⟩ := charge (valid h).1 i u
    exact ⟨y,.next u (valid h).1 v r (valid g).1 p,w,by rw [e,put_size,s]⟩

theorem repeated (k : ℕ) :
    ∃ x, Valid x ∧ k ≤ Nat.log 2 (size x) ∧ Nat.log 2 (size x) ≤ 2*k ∧
      ∀ m, ∃ y, Pairs k x y m ∧ size y=size x := by
  obtain ⟨x,h⟩ := exists_hard k
  exact ⟨x,(valid h).1,(logs h).1,(logs h).2,fun m => by
    obtain ⟨y,a,_,b⟩ := again h m
    exact ⟨y,a,b⟩⟩

end AlgorithmAnalysis.AVL
