module
public import Mathlib.Tactic.Linarith

/-! Sequential access, after Kakimura and Terai (ISAAC 2026).
The state retains only the unvisited right subtree. Costs are single
rotations. Colors are existential derivations and credits are doubled.
A previously unexposed subtree releases seven half-units at the bottom
of its left spine. This also covers a possible change at its parent. -/
@[expose] public section
namespace AlgorithmAnalysis.Sequential

inductive Tree
  | nil
  | node (l r : Tree)
open AlgorithmAnalysis.Sequential.Tree

def size : Tree → ℕ
  | nil => 0
  | node l r => size l + size r + 1

def depth : Tree → ℕ
  | nil => 0
  | node l _ => depth l + 1

def alpha (v : ℕ) := if v = 0 then 10 else 2*(3-v)
def red (h g : ℕ) := h*h + alpha (g-h)
def black (h : ℕ) := max 2 (4*h-4)

inductive Red : Tree → ℕ → ℕ → Prop
  | cold (t) : Red t 0 (11*size t)
  | hot {l r h g a b} : Red l h a → Red r g b → h ≤ g+1 →
      Red (node l r) (g+1) (a+b+red h (g+1))

inductive Warm : Tree → ℕ → ℕ → Prop
  | leaf : Warm nil 0 0
  | hot {l r h g a b} : Warm l h a → Red r g b → h ≤ g+1 →
      Warm (node l r) (g+1) (a+b+red h (g+1))

inductive Top : Tree → ℕ → Prop
  | leaf : Top nil 0
  | hot {l r h a b} : Red l h a → Top r b →
      Top (node l r) (a+b+black h)

variable {i j h g a b c d k : ℕ} {l r s t u : Tree}

theorem start (t : Tree) : ∃ a, Top t a ∧ a ≤ 11*size t := by
  induction t with
  | nil => exact ⟨_,.leaf,le_rfl⟩
  | node l r _ ih =>
    obtain ⟨_,p,q⟩ := ih
    exact ⟨_,.hot (.cold l) p,by simp [black,size]; omega⟩

theorem first (t : Tree) : ∃ h a, Warm t h a ∧
    (h=0 ∧ a=11*size t ∨ h=1 ∧ a+7≤11*size t) := by
  induction t with
  | nil => exact ⟨_,_,.leaf,by simp [size]⟩
  | node l r ih _ =>
    obtain ⟨h,a,p,q⟩ := ih
    refine ⟨_,_,.hot p (.cold r) (by omega),.inr ⟨rfl,?_⟩⟩
    rw [size]
    rcases q with ⟨rfl,q⟩|⟨rfl,q⟩ <;> simp [red,alpha] <;> omega

theorem activate (w : Red t g a) :
    ∃ h b, Warm t h b ∧ (h=g ∧ b≤a ∨ g=0 ∧ h=1 ∧ b+7≤a) := by
  induction w with
  | cold t =>
    obtain ⟨h,b,p,q⟩ := first t
    exact ⟨h,b,p,by omega⟩
  | @hot l r h g a b _ z e ih _ =>
    obtain ⟨i,j,p,q⟩ := ih
    refine ⟨_,_,.hot p z (by omega),.inl ⟨rfl,?_⟩⟩
    rcases q with ⟨rfl,q⟩|⟨rfl,rfl,q⟩
    · omega
    unfold red alpha; split_ifs <;> omega

/-- Repeated bottom-up left-left zig-zig steps, before the last
zig or zig-zag. The minimum itself is omitted from the output. -/
inductive Peel : Tree → Tree → ℕ → Prop
  | one {r : Tree} : Peel (node nil r) r 0
  | two {t u r s : Tree} {k : ℕ} : Peel t u k →
      Peel (node (node t r) s) (node u (node r s)) (k+2)

theorem rebate (x y : ℕ) :
    alpha (x+y) + alpha (y+1) + 6 ≤ alpha x + alpha y + 2*x := by
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [alpha,a,b] <;> omega

theorem pair (hx : i ≤ j+1) (hy : j ≤ g) (e : h ≤ i+1) :
    red h (g+1+1) + red j (g+1) + 4 ≤ red i (j+1) + red (j+1) (g+1) := by
  have v := rebate (j+1-i) (g-j)
  rw [show j+1-i+(g-j)=g+1-i by omega,show g-j+1=g+1-j by omega] at v
  have q : alpha (g+2-h) ≤ alpha (g+1-i) := by unfold alpha; split_ifs <;> omega
  unfold red
  rw [show g+1-(j+1)=g-j by omega]
  have b : i + (j+1-i) = j+1 := by omega
  nlinarith only [v,q,b,Nat.mul_le_mul e e]

theorem bottom (hx : i ≤ j+1) (hy : j ≤ g) (e : h+1=i) :
    red h (g+1+1) + red j (g+1) + 12 ≤ red i (j+1) + red (j+1) (g+1) + alpha i := by
  have v := rebate (j+1-i) (g-j)
  rw [show j+1-i+(g-j)=g+1-i by omega,show g-j+1=g+1-j by omega] at v
  have q : alpha (g+2-h) ≤ alpha (g+1-i) := by unfold alpha; split_ifs <;> omega
  have u : 6 ≤ 2*i+alpha i := by unfold alpha; split_ifs <;> omega
  unfold red
  rw [show g+1-(j+1)=g-j by omega]
  have b : i + (j+1-i) = j+1 := by omega
  subst i
  nlinarith only [v,q,u,b,Nat.zero_le h]


theorem peel (p : Peel t u k) (w : Warm t g a) :
    ∃ h b, Red u h b ∧ 0<g ∧
      ((h+1=g ∧ k=0 ∧ b+alpha g≤a) ∨ (h=g+1 ∧ b+2*k+8≤a)) := by
  induction p generalizing g a with
  | one =>
    cases w with
    | hot v z _ =>
      cases v
      exact ⟨_,_,z,by omega,.inl ⟨rfl,rfl,by simp [red]⟩⟩
  | two _ ih =>
    cases w with
    | @hot _ _ _ g _ _ v y e =>
      cases v with
      | @hot _ _ i j _ _ x z q =>
        obtain ⟨h,b,r,m,o⟩ := ih x
        refine ⟨_,_,.hot r (.hot z y (by omega)) (by omega),by omega,.inr ⟨rfl,?_⟩⟩
        rcases o with ⟨d,rfl,l⟩|⟨d,l⟩
        · have := bottom (g:=g) q (by omega) d; omega
        have := pair (g:=g) (h:=h) q (by omega) (by omega); omega

/-- Last zig or zig-zag. On the very first access the missing
sentinel saves a single rotation in either case. -/
inductive Access : Tree → Tree → ℕ → Prop
  | even {t u : Tree} {k : ℕ} : Peel t u k → Access t u (k+1)
  | odd {t u r : Tree} {k : ℕ} : Peel t u k → Access (node t r) (node u r) (k+2)

theorem finish1 (hx : i ≤ j+1) (e : h+1=i) :
    black h + black j + 6 ≤ alpha i + red i (j+1) + black (j+1) := by
  have w : 4*i ≤ i*i + 4 := by nlinarith [sq_nonneg ((i:ℤ)-2)]
  have v : i≥3 → 4*i+1 ≤ i*i+4 := by
    intro q; nlinarith [Nat.mul_le_mul q (show 1 ≤ i-2 by omega)]
  by_cases l : i≤2
  · have b : i*i ≥ 3*i-2 := by rcases (show i=1 ∨ i=2 by omega) with rfl|rfl <;> decide
    unfold black alpha red
    unfold alpha; split_ifs <;> omega
  unfold black red; specialize v (by omega); omega

theorem finish2 (hx : i ≤ j+1) (e : h=i+1) (q : 0<i) :
    black h + black j ≤ red i (j+1) + black (j+1) + 2 := by
  have w : 4*i ≤ i*i + 4 := by nlinarith [sq_nonneg ((i:ℤ)-2)]
  unfold black red alpha; split_ifs <;> omega

theorem access (p : Access t u k) (v : Top t a) : ∃ b, Top u b ∧ b+2*k≤a := by
  cases v with
  | leaf => cases p with | even r => cases r
  | hot x y =>
    obtain ⟨i,j,w,q⟩ := activate x
    cases p with
    | odd r =>
      obtain ⟨h,b,z,l,c⟩ := peel r w
      refine ⟨_,.hot z y,?_⟩
      rcases c with ⟨p,rfl,m⟩|⟨p,m⟩
      · unfold black at *; unfold alpha at m; split_ifs at * <;> omega
      unfold black; omega
    | even r =>
      cases r with
      | one => exact ⟨_,y,by unfold black; omega⟩
      | two r =>
        cases w with
        | @hot _ _ _ g _ _ w z d =>
          obtain ⟨h,b,f,l,c⟩ := peel r w
          refine ⟨_,.hot f (.hot z y),?_⟩
          rcases c with ⟨p,rfl,m⟩|⟨p,m⟩
          · have u := finish1 d p; unfold black at *; omega
          have u := finish2 d p l; unfold black at *; omega

theorem next (t : Tree) : t=nil ∨ ∃ u k, Access t u k := by
  induction t with
  | nil => exact .inl rfl
  | node l r ih _ =>
    right
    rcases ih with rfl|⟨u,k,p⟩
    · exact ⟨_,_,.even .one⟩
    cases p with
    | even p => exact ⟨_,_,.odd p⟩
    | odd p => exact ⟨_,_,.even (.two p)⟩

theorem length (p : Peel t u k) :
    size t=size u+1 ∧ depth t=k+1 := by
  induction p with
  | one => simp [depth,size]
  | two _ ih => simp only [depth,size]; omega

theorem work (p : Access t u k) :
    size t=size u+1 ∧ depth t=k ∧ k>0 := by
  cases p with
  | even q => exact ⟨(length q).1,(length q).2,by omega⟩
  | odd q => have := length q; simp only [size,depth]; omega

inductive Scan : Tree → ℕ → Prop
  | empty : Scan nil 0
  | visit {t u : Tree} {k j : ℕ} : Access t u k → Scan u j → Scan t (k+j)

theorem complete (t : Tree) : ∃ k, Scan t k := by
  rcases next t with rfl|⟨u,k,p⟩
  · exact ⟨_,.empty⟩
  have : size u < size t := by have := work p; omega
  obtain ⟨j,z⟩ := complete u
  exact ⟨_,.visit p z⟩
termination_by size t

theorem telescoping (s : Scan t k) (w : Top t a) : 2*k ≤ a := by
  induction s generalizing a with
  | empty => omega
  | visit p _ ih =>
    obtain ⟨b,z,q⟩ := access p w
    specialize ih z; omega

def rotations (k : ℕ) := k-1

theorem sequential (s : Scan t k) : 2 * rotations k ≤ 11 * size t ∧
    (t ≠ nil → 2 * rotations k + 2 ≤ 11 * size t) := by
  obtain ⟨a,p,l⟩ := start t
  have := telescoping s p
  unfold rotations
  cases s with
  | empty => simp
  | visit r _ => have := work r; omega

def chain : ℕ → Tree
  | 0 => nil
  | n+1 => node (chain n) nil

theorem sharp (n : ℕ) : size (chain (n+1))=n+1 ∧
    ∃ u k, Access (chain (n+1)) u k ∧ rotations k=n := by
  have z (d : ℕ) : size (chain d)=d ∧ depth (chain d)=d := by
    induction d <;> simp_all [size,depth,chain]
  rcases next (chain (n+1)) with h|⟨u,k,p⟩
  · simp [chain] at h
  exact ⟨(z _).1,u,k,p,by have := (work p).2.1; rw [(z _).2] at this; unfold rotations; omega⟩
end AlgorithmAnalysis.Sequential
