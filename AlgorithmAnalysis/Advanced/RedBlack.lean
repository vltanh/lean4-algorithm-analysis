module
public import AlgorithmAnalysis.Advanced.TreeSpace

@[expose] public section
/-! The standard bottom-up red-black updates on ranked shapes. Keys
are erased from this model. Inorder rank selects a gap for insertion
and a node for deletion. When there are two children, deleting a node
reduces to deleting the first rank of its right subtree. -/
namespace AlgorithmAnalysis.RedBlack
open RedBlackHeight RedBlackHeight.Tree

def red : Tree → Bool
  | empty => false
  | node c _ _ => c

def dark : Tree → Tree
  | empty => empty
  | node _ l r => node false l r

/-- First argument is the side receiving the recursive update. -/
def fork (s c : Bool) (x y : Tree) := if s then node c x y else node c y x
def near (s : Bool) : Tree → Tree
  | empty => empty
  | node _ l r => if s then l else r
def far (s : Bool) := near (!s)

variable {b c s : Bool} {k : ℕ} {x y : Tree}

@[simp] theorem shade (s c x y) : red (fork s c x y) = c := by cases s <;> rfl
@[simp] theorem first (s c x y) : near s (fork s c x y) = x := by cases s <;> rfl
@[simp] theorem last (s c x y) : far s (fork s c x y) = y := by cases s <;> rfl
@[simp] theorem nodes (s c x y) : size (fork s c x y) = size x + size y + 1 := by
  cases s <;> simp [fork,size,Nat.add_comm]
@[simp] theorem dim (s c x y) : height (fork s c x y) = max (height x) (height y)+1 := by
  cases s <;> simp [fork,height,max_comm]
@[simp] theorem dark_fork (s c x y) : dark (fork s c x y) = fork s false x y := by
  cases s <;> rfl

theorem weaken (h : Valid false k x) : Valid b k x := by
  cases h with
  | empty => exact .empty _
  | black _ a d => exact .black _ a d

theorem black (s : Bool) (u : Valid true k x) (v : Valid true k y) :
    Valid b (k+1) (fork s false x y) := by
  cases s
  · exact .black _ v u
  exact .black _ u v

theorem bright (s : Bool) (u : Valid false k x) (v : Valid false k y) :
    Valid true k (fork s true x y) := by
  cases s
  · exact .red v u
  exact .red u v

theorem view (s : Bool) (h : Valid b k x) :
    (x=empty ∧ k=0) ∨
    (∃ l r, x=fork s true l r ∧ b=true ∧ Valid false k l ∧ Valid false k r) ∨
    ∃ l r j, x=fork s false l r ∧ k=j+1 ∧ Valid true j l ∧ Valid true j r := by
  cases h with
  | empty => exact .inl ⟨rfl,rfl⟩
  | red a d =>
    cases s
    · exact .inr (.inl ⟨_,_,rfl,rfl,d,a⟩)
    exact .inr (.inl ⟨_,_,rfl,rfl,a,d⟩)
  | black _ a d =>
    cases s
    · exact .inr (.inr ⟨_,_,_,rfl,rfl,d,a⟩)
    exact .inr (.inr ⟨_,_,_,rfl,rfl,a,d⟩)

theorem red_view (s : Bool) (h : Valid b k x) (e : red x = true) :
    ∃ l r, x=fork s true l r ∧ Valid false k l ∧ Valid false k r := by
  rcases view s h with ⟨rfl,_⟩|⟨l,r,rfl,_,u,v⟩|⟨l,r,j,rfl,_⟩
  · contradiction
  · exact ⟨_,_,rfl,u,v⟩
  · simp at e

theorem not_red (h : Valid b k x) (e : red x = false) : Valid false k x := by
  cases h with
  | empty => exact .empty _
  | red => contradiction
  | black _ a d => exact .black _ a d

structure Ins where
  t : Tree
  conflict : Option Bool
  turns : ℕ
  paint : ℕ

/-- An unresolved red root or red-red conflict can only travel upward
before any rotation has been performed. -/
inductive Up (b : Bool) (k : ℕ) : Ins → Prop
  | done {x : Tree} {m p : ℕ} : Valid b k x → m≤2 → Up b k ⟨x,none,m,p⟩
  | rise {l r : Tree} {s : Bool} {p : ℕ} : Valid false k l → Valid false k r →
      Up b k ⟨fork s true l r,none,0,p⟩
  | clash {l r u : Tree} {s f : Bool} {p : ℕ} : b=true → Valid false k l → Valid false k r → Valid false k u →
      Up b k ⟨fork s true (fork f true l r) u,some s,0,p⟩

/-- First repair a red parent or report the position of the conflict. -/
def atRed (s : Bool) (z : Ins) (u : Tree) : Ins :=
  ⟨fork s true z.t u, if red z.t then some s else none,z.turns,z.paint⟩

theorem red_step (s : Bool) {z : Ins} (a : Up false k z) (v : Valid false k y) :
    Up true k (atRed s z y) := by
  cases a with
  | done h e =>
    have q : red _ = false := show red _ = false from by
      -- A black slot does not accept a red node.
      exact (show ∀ t, Valid false k t → red t = false from by
        intro t b; cases b <;> rfl) _ h
    simp [atRed,q]
    exact .done (bright s h v) e
  | rise l r =>
    simp [atRed]
    exact .clash rfl l r v
  | clash e => contradiction


def atBlack (s : Bool) (z : Ins) (u : Tree) : Ins :=
  match z.conflict with
  | none => ⟨fork s false z.t u,none,z.turns,z.paint⟩
  | some e =>
    if red u then ⟨fork s true (dark z.t) (dark u),none,0,z.paint+3⟩
    else if e=s then
      ⟨fork s false (near s z.t) (fork s true (far s z.t) u),none,1,z.paint+2⟩
    else
      let m := far s z.t
      ⟨fork s false (fork s true (near s z.t) (near s m))
        (fork s true (far s m) u),none,2,z.paint+2⟩

theorem black_step (s : Bool) {z : Ins} (a : Up true k z) (v : Valid true k y) :
    Up b (k+1) (atBlack s z y) ∧ size (atBlack s z y).t = size z.t + size y + 1 := by
  cases a with
  | done h e => exact ⟨.done (black s h v) e,nodes _ _ _ _⟩
  | rise l r => exact ⟨.done (black s (bright _ l r) v) (by exact (by decide : 0≤2)),nodes _ _ _ _⟩
  | @clash l r u e f p _ L R U =>
    cases w : red y with
    | true =>
      obtain ⟨i,j,rfl,x1,x2⟩ := red_view s v w
      simp only [atBlack,w,ite_true,dark_fork,nodes]
      exact ⟨.rise (black e (bright f L R) (weaken U)) (black s (weaken x1) (weaken x2)),trivial⟩
    | false =>
      have Y := not_red v w
      by_cases q : e=s
      · subst e
        simp only [atBlack,w,Bool.false_eq_true,ite_false,ite_true,first,last,nodes]
        exact ⟨.done (black s (bright f L R) (bright s U Y)) (by decide),by omega⟩
      have he : e = !s := by cases e <;> cases s <;> simp_all
      subst e
      cases s <;> cases f
      all_goals
        simp only [atBlack,w,Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true,
          Bool.true_eq_false,nodes]
        first
        | exact ⟨.done (black _ (bright _ U L) (bright _ R Y)) (by decide),by
            simp [fork,near,far]; omega⟩
        | exact ⟨.done (black _ (bright _ U R) (bright _ L Y)) (by decide),by
            simp [fork,near,far]; omega⟩

def up (s c : Bool) (z : Ins) (u : Tree) := if c then atRed s z u else atBlack s z u

theorem paintUp (s c : Bool) (z : Ins) (u : Tree) : (up s c z u).paint ≤ z.paint+3 := by
  unfold up atRed atBlack
  split
  · exact Nat.le_add_right _ _
  cases z.conflict <;> simp only <;> (try split_ifs) <;> simp

def put : Tree → ℕ → Ins
  | empty,_ => ⟨node true empty empty,none,0,0⟩
  | node c l r,i =>
    if i ≤ size l then up true c (put l i) r else up false c (put r (i-size l-1)) l

theorem insert (h : Valid b k x) (i : ℕ) :
    Up b k (put x i) ∧ size (put x i).t = size x+1 ∧ (put x i).paint ≤ 3*height x := by
  induction h generalizing i with
  | empty b => exact ⟨.rise (s:=true) (.empty _) (.empty _),rfl,le_rfl⟩
  | @red k l r a v ih jh =>
    rw [put,height,size]
    split
    · obtain ⟨u,m,e⟩ := ih i
      refine ⟨red_step true u v,?_,?_⟩
      · simp [up,atRed,m]; omega
      · have := paintUp true true (put l i) r; omega
    · obtain ⟨u,m,e⟩ := jh (i-size l-1)
      refine ⟨red_step false u a,?_,?_⟩
      · simp [up,atRed,m]; omega
      · have := paintUp false true (put r (i-size l-1)) l; omega
  | @black k l r flag a v ih jh =>
    rw [put,height,size]
    split
    · obtain ⟨u,m,e⟩ := ih i
      obtain ⟨d,p⟩ := black_step (b:=flag) true u v
      exact ⟨d,by rw [show up true false = atBlack true from rfl,p]; omega,by
        have := paintUp true false (put l i) r; omega⟩
    · obtain ⟨u,m,e⟩ := jh (i-size l-1)
      obtain ⟨d,p⟩ := black_step (b:=flag) false u a
      exact ⟨d,by rw [show up false false = atBlack false from rfl,p]; omega,by
        have := paintUp false false (put r (i-size l-1)) l; omega⟩


structure Edit where
  t : Tree
  turns : ℕ
  paint : ℕ

def add (x : Tree) (i : ℕ) : Edit :=
  let a := put x i
  ⟨dark a.t,a.turns,a.paint+(red a.t).toNat⟩

theorem insertion (h : Valid false k x) (i : ℕ) :
    let a := add x i
    (∃ j, Valid false j a.t) ∧ size a.t = size x + 1 ∧ a.turns ≤ 2 ∧
      a.paint ≤ 3*height x+1 ∧ height a.t ≤ 2*Nat.log 2 (size x+2) := by
  obtain ⟨u,z,paintBound⟩ := insert h i
  unfold add
  generalize put x i = w at *
  suffices (∃ j, Valid false j (dark w.t)) ∧ size (dark w.t) = size w.t ∧ w.turns ≤ 2 by
    obtain ⟨⟨j,v⟩,e,g⟩ := this
    have p := logarithmic v
    rw [e,z] at p
    have m : (red w.t).toNat ≤ 1 := by cases red w.t <;> decide
    exact ⟨⟨j,v⟩,e.trans z,g,by dsimp only; omega,p⟩
  cases u with
  | done v m =>
    cases v
    · exact ⟨⟨_,.empty _⟩,rfl,m⟩
    · next l r => exact ⟨⟨_,.black _ l r⟩,rfl,m⟩
  | rise l r =>
    simp only [dark_fork,nodes]
    exact ⟨⟨_,black _ (weaken l) (weaken r)⟩,trivial,by decide⟩
  | clash e => contradiction

structure Del extends Edit where
  debt : Bool

def bh (c : Bool) (k : ℕ) := if c then k else k+1

/-- A deficit has a black root one black level short. -/
def Down (b : Bool) (k : ℕ) (z : Del) :=
  if z.debt then z.turns=0 ∧ ∃ j, k=j+1 ∧ Valid false j z.t
  else z.turns ≤ 3 ∧ Valid b k z.t

/-- A black sibling. Prefer the far nephew, then the near nephew.
With neither nephew red, recolor and transfer the deficit. -/
def blackFix (s c : Bool) (x y : Tree) (p : ℕ) : Del :=
  let l := near s y
  let r := far s y
  if red r then
    ⟨⟨fork s c (fork s false x l) (dark r),1,p+1+2*c.toNat⟩,false⟩
  else if red l then
    ⟨⟨fork s c (fork s false x (near s l)) (fork s false (far s l) r),2,p+3+2*c.toNat⟩,false⟩
  else ⟨⟨fork s false x (fork s true l r),0,p+1+c.toNat⟩,!c⟩

theorem parent (s : Bool) (cb : c=true → b=true)
    (l : Valid false k x) (r : Valid false k y) : Valid b (bh c k) (fork s c x y) := by
  cases c
  · exact black s (weaken l) (weaken r)
  rw [cb rfl]
  exact bright s l r

theorem nephews (s c : Bool) (p : ℕ) (cb : c=true → b=true) (u : Valid false k x)
    (v : Valid false (k+1) y) :
    let a := blackFix s c x y p
    Down b (bh c (k+1)) a ∧ size a.t = size x + size y + 1 ∧
      a.paint ≤ p+5 ∧ a.turns ≤ 2 ∧ (c=true → a.debt=false) := by
  obtain ⟨l,r,_,rfl,e,L,R⟩ := (view s v).resolve_left (by simp) |>.resolve_left (by simp)
  cases Nat.succ.inj e
  have q : c.toNat ≤ 1 := by cases c <;> decide
  cases er : red r with
  | true =>
    obtain ⟨i,j,rfl,m,n⟩ := red_view s R er
    simp only [blackFix,first,last,er,ite_true,dark_fork,nodes,Down,Bool.false_eq_true,ite_false]
    exact ⟨⟨by decide,parent s cb (black s (weaken u) L)
      (black s (weaken m) (weaken n))⟩,by omega,by omega,by decide,by simp⟩
  | false =>
    cases el : red l with
    | true =>
      obtain ⟨i,j,rfl,m,n⟩ := red_view s L el
      simp only [blackFix,first,last,er,el,ite_true,nodes,Down,Bool.false_eq_true,ite_false]
      exact ⟨⟨by decide,parent s cb (black s (weaken u) (weaken m))
        (black s (weaken n) R)⟩,by omega,by omega,by decide,by simp⟩
    | false =>
      have w := bright s (not_red L el) (not_red R er)
      cases c
      · simp only [blackFix,first,last,er,el,nodes,Down,Bool.false_eq_true,ite_false,
          Bool.not_false,ite_true]
        exact ⟨⟨trivial,_,rfl,black s (weaken u) w⟩,trivial,by omega,by decide,by simp⟩
      · simp only [blackFix,first,last,er,el,nodes,Down,Bool.false_eq_true,ite_false,
          Bool.not_true]
        exact ⟨⟨by decide,black s (weaken u) w⟩,trivial,by omega,by decide,by simp⟩


def raiseDebt (s c : Bool) (z : Del) (y : Tree) : Del :=
  if z.debt then
    if red y then
      let a := blackFix s true z.t (near s y) (z.paint+2)
      ⟨⟨fork s false a.t (far s y),a.turns+1,a.paint⟩,false⟩
    else blackFix s c z.t y z.paint
  else ⟨⟨fork s c z.t y,z.turns,z.paint⟩,false⟩

theorem repair (s c : Bool) {z : Del} (cb : c=true → b=true) (u : Down (!c) k z)
    (v : Valid (!c) k y) :
    let a := raiseDebt s c z y
    Down b (bh c k) a ∧ size a.t = size z.t + size y + 1 ∧ a.paint ≤ z.paint+7 := by
  cases p : z.debt with
  | false =>
    simp only [Down,p,Bool.false_eq_true,ite_false] at u
    simp only [raiseDebt,Down,p,Bool.false_eq_true,ite_false,nodes]
    refine ⟨⟨u.1,?_⟩,trivial,by omega⟩
    cases c
    · exact black s u.2 v
    exact parent s cb u.2 v
  | true =>
    simp only [Down,p,ite_true] at u
    obtain ⟨_,j,rfl,a⟩ := u
    cases e : red y with
    | false =>
      obtain ⟨g,l,r,_,_⟩ := nephews s c z.paint cb a (not_red v e)
      simp only [raiseDebt,p,e,ite_true,Bool.false_eq_true,ite_false]
      exact ⟨g,l,by omega⟩
    | true =>
      have cc : c=false := by
        cases c
        · rfl
        cases v
        contradiction
      subst c
      obtain ⟨l,r,rfl,L,R⟩ := red_view s v e
      obtain ⟨g,h,t,w,q⟩ := nephews s true (z.paint+2) (b:=true) (fun _ => rfl) a L
      simp only [Down,q rfl,Bool.false_eq_true,ite_false] at g
      simp only [raiseDebt,p,e,ite_true,first,last,Down,Bool.false_eq_true,ite_false,nodes]
      exact ⟨⟨by omega,black s g.2 (weaken R)⟩,by omega,by omega⟩

/-- Splice when the selected root has no right child. Otherwise a
root deletion asks for rank zero of the right subtree. -/
def splice (c : Bool) (l : Tree) : Del :=
  ⟨⟨dark l,0,(red l).toNat⟩,!c && !red l⟩

def erase : Tree → ℕ → Del
  | empty,_ => ⟨⟨empty,0,0⟩,false⟩
  | node c l r,i =>
    if i < size l then raiseDebt true c (erase l i) r
    else if size r = 0 then splice c l
    else raiseDebt false c (erase r (i-size l-1)) l

theorem darkSize (x : Tree) : size (dark x) = size x := by cases x <;> rfl

theorem baseDelete (c : Bool) (u : Valid (!c) k x) (v : Valid (!c) k y)
    (e : size y = 0) : Down b (bh c k) (splice c x) := by
  have z : k=0 := by
    rcases view true v with ⟨_,q⟩|⟨l,r,rfl,_⟩|⟨l,r,j,rfl,_⟩
    · exact q
    · simp at e
    · simp at e
  subst k
  cases c with
  | false =>
    cases u with
    | empty => exact ⟨rfl,0,rfl,.empty _⟩
    | red l r => exact ⟨by exact (by decide : 0≤3),.black _ (weaken l) (weaken r)⟩
  | true =>
    cases u
    exact ⟨by exact (by decide : 0≤3),.empty _⟩

theorem branch (c : Bool) (cb : c=true → b=true)
    (u : Valid (!c) k x) (v : Valid (!c) k y)
    (left : ∀ i < size x, Down (!c) k (erase x i) ∧ size (erase x i).t+1 = size x ∧
      (erase x i).paint ≤ 7*height x)
    (right : ∀ i < size y, Down (!c) k (erase y i) ∧ size (erase y i).t+1 = size y ∧
      (erase y i).paint ≤ 7*height y)
    (i : ℕ) (hi : i < size (node c x y)) :
    Down b (bh c k) (erase (node c x y) i) ∧
      size (erase (node c x y) i).t+1 = size (node c x y) ∧
      (erase (node c x y) i).paint ≤ 7*height (node c x y) := by
  rw [size] at hi
  rw [erase,size,height]
  split
  · next h =>
    obtain ⟨a,l,r⟩ := left _ h
    obtain ⟨d,f,g⟩ := repair true c cb a v
    exact ⟨d,by omega,by omega⟩
  split
  · next e =>
    refine ⟨baseDelete c u v e,?_,?_⟩
    · simp [splice,darkSize,e]
    · simp only [splice]; cases red x <;> simp; omega
  · obtain ⟨a,l,r⟩ := right (i-size x-1) (by omega)
    obtain ⟨d,f,g⟩ := repair false c cb a u
    exact ⟨d,by omega,by omega⟩

theorem erase_spec (h : Valid b k x) (i : ℕ) (e : i < size x) :
    Down b k (erase x i) ∧ size (erase x i).t+1 = size x ∧
      (erase x i).paint ≤ 7*height x := by
  induction h generalizing i with
  | empty => simp [size] at e
  | red u v l r => exact branch true (fun _ => rfl) u v l r i e
  | black b u v l r => exact branch false (by simp) u v l r i e

theorem deletion (h : Valid false k x) (i : ℕ) (e : i < size x) :
    let a := erase x i
    (∃ j, Valid false j a.t) ∧ size a.t+1 = size x ∧ a.turns ≤ 3 ∧
      a.paint ≤ 7*height x ∧ height a.t ≤ 2*Nat.log 2 (size x) := by
  obtain ⟨a,g,p⟩ := erase_spec h i e
  have r : (erase x i).turns ≤ 3 ∧ ∃ j, Valid false j (erase x i).t := by
    unfold Down at a
    split at a
    · obtain ⟨t,j,_,v⟩ := a
      exact ⟨by omega,j,v⟩
    exact ⟨a.1,k,a.2⟩
  obtain ⟨t,j,v⟩ := r
  exact ⟨⟨_,v⟩,g,t,p,by simpa only [g] using logarithmic v⟩

def inside : Tree := node false (node true empty empty) empty
def cascade : Tree :=
  let a := node false empty empty
  let b := node false (node true empty empty) empty
  node false a (node true b a)

theorem sharp_add :
    Valid false 1 inside ∧ 1 ≤ size inside ∧ (add inside 1).turns = 2 ∧
      (add inside 1).paint = 2 := by
  exact ⟨.black _ (.red (.empty _) (.empty _)) (.empty _),by decide,rfl,rfl⟩

theorem sharp_erase :
    Valid false 2 cascade ∧ 0 < size cascade ∧ (erase cascade 0).turns = 3 ∧
      (erase cascade 0).paint = 7 := by
  exact ⟨.black _ (.black _ (.empty _) (.empty _))
    (.red (.black _ (.red (.empty _) (.empty _)) (.empty _))
      (.black _ (.empty _) (.empty _))),by decide,rfl,rfl⟩

end AlgorithmAnalysis.RedBlack
