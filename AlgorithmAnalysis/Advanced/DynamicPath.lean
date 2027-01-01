module
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

/-! Weighted preferred paths. A node records the size of its virtual
children together with its identifier. Inorder is root to leaf.
Bottom-up splaying uses a zipper, with the nearest parent first. -/
@[expose] public section
namespace AlgorithmAnalysis.DynamicPath
structure Key where
  name : ℕ
  side : ℕ
inductive Tree
  | nil
  | node (l : Tree) (x : Key) (r : Tree)
open AlgorithmAnalysis.DynamicPath.Tree

def mass : Tree → ℕ
  | nil => 0
  | node l x r => mass l + x.side + 1 + mass r

def path : Tree → List Key
  | nil => []
  | node l x r => path l ++ x::path r

def rank (t : Tree) := Nat.log 2 (mass t)

def pot : Tree → ℕ
  | nil => 0
  | node l x r => pot l + pot r + 2*rank (node l x r)

theorem gap {x y : ℕ} (hx : 0<x) (d : x*2 ≤ y) :
    Nat.log 2 x+1 ≤ Nat.log 2 y := by
  rw [← Nat.log_mul_base (by decide) hx.ne']
  exact Nat.log_mono_right d

theorem apart {x y z : ℕ} (a : 0<x) (b : 0<y) (h : x+y ≤ z) :
    Nat.log 2 x + Nat.log 2 y + 1 ≤ 2*Nat.log 2 z := by
  have l := Nat.log_mono_right (b:=2) (show x≤z by omega)
  have r := Nat.log_mono_right (b:=2) (show y≤z by omega)
  rcases le_total x y with e|e
  · have := gap a (y:=z) (by omega)
    omega
  have := gap b (y:=z) (by omega)
  omega

inductive Frame
  | L (x : Key) (r : Tree)
  | R (l : Tree) (x : Key)
open Frame

def put (t : Tree) : Frame → Tree
  | L x r => node t x r
  | R l x => node l x t

def zig (l : Tree) (_x : Key) (r : Tree) : Frame → Tree × Tree
  | L y b => (l,node r y b)
  | R b y => (node b y l,r)

def twice (l : Tree) (_x : Key) (r : Tree) : Frame → Frame → Tree × Tree
  | L y b, L z c => (l,node r y (node b z c))
  | R b y, R c z => (node (node c z b) y l,r)
  | L y b, R c z => (node c z l,node r y b)
  | R b y, L z c => (node b y l,node r z c)

theorem once (l : Tree) (x : Key) (r : Tree) (f : Frame) :
    let t := node l x r
    let u := put t f
    let q := zig l x r f
    let w := node q.1 x q.2
    mass w = mass u ∧ path w = path u ∧
      pot w + 6*rank t ≤ pot u + 6*rank u := by
  cases f <;> simp only [zig,put,path,List.append_assoc,List.cons_append,pot,rank,mass]
  · rename_i y b
    have a := Nat.log_mono_right (b:=2) (show mass r+y.side+1+mass b ≤
      mass l+x.side+1+mass r+y.side+1+mass b by omega)
    have d := Nat.log_mono_right (b:=2) (show mass l+x.side+1+mass r ≤
      mass l+x.side+1+mass r+y.side+1+mass b by omega)
    grind
  rename_i b y
  have a := Nat.log_mono_right (b:=2) (show mass b+y.side+1+mass l ≤
      mass b+y.side+1+(mass l+x.side+1+mass r) by omega)
  have d := Nat.log_mono_right (b:=2) (show mass l+x.side+1+mass r ≤
      mass b+y.side+1+(mass l+x.side+1+mass r) by omega)
  grind

theorem straight {X Y Z B C : ℕ} (p : 0<X) (w : 0<C) (i : X≤Y) (j : B≤Z)
    (k : X+C≤Z) :
    2 + 2*Nat.log 2 B + 2*Nat.log 2 C + 6*Nat.log 2 X ≤
      2*Nat.log 2 X + 2*Nat.log 2 Y + 6*Nat.log 2 Z := by
  have := apart p w k
  have := Nat.log_mono_right (b:=2) i
  have := Nat.log_mono_right (b:=2) j
  omega

theorem bent {X Y Z B C : ℕ} (p : 0<B) (w : 0<C) (i : X≤Y) (j : X≤Z)
    (k : B+C≤Z) :
    2 + 2*Nat.log 2 B + 2*Nat.log 2 C + 6*Nat.log 2 X ≤
      2*Nat.log 2 X + 2*Nat.log 2 Y + 6*Nat.log 2 Z := by
  have := apart p w k
  have := Nat.log_mono_right (b:=2) i
  have := Nat.log_mono_right (b:=2) j
  omega

theorem pair (l : Tree) (x : Key) (r : Tree) (f g : Frame) :
    let t := node l x r
    let u := put (put t f) g
    let q := twice l x r f g
    let w := node q.1 x q.2
    mass w = mass u ∧ path w = path u ∧
      2 + pot w + 6*rank t ≤ pot u + 6*rank u := by
  cases f <;> cases g
  · rename_i y b z c
    have h := straight (X:=mass (node l x r)) (Y:=mass (node (node l x r) y b))
      (Z:=mass (node (node (node l x r) y b) z c)) (B:=mass (node r y (node b z c)))
      (C:=mass (node b z c)) (by simp [mass]) (by simp [mass])
      (by simp only [mass]; omega) (by simp only [mass]; omega) (by simp only [mass]; omega)
    simp only [twice,put,pot,rank,path,List.append_assoc,List.cons_append,mass] at *
    grind
  · rename_i y b c z
    have h := bent (X:=mass (node l x r)) (Y:=mass (node (node l x r) y b))
      (Z:=mass (node c z (node (node l x r) y b))) (B:=mass (node c z l))
      (C:=mass (node r y b)) (by simp [mass]) (by simp [mass])
      (by simp only [mass]; omega) (by simp only [mass]; omega) (by simp only [mass]; omega)
    simp only [twice,put,pot,rank,path,List.append_assoc,List.cons_append,mass] at *
    grind
  · rename_i b y z c
    have h := bent (X:=mass (node l x r)) (Y:=mass (node b y (node l x r)))
      (Z:=mass (node (node b y (node l x r)) z c)) (B:=mass (node b y l))
      (C:=mass (node r z c)) (by simp [mass]) (by simp [mass])
      (by simp only [mass]; omega) (by simp only [mass]; omega) (by simp only [mass]; omega)
    simp only [twice,put,pot,rank,path,List.append_assoc,List.cons_append,mass] at *
    grind
  rename_i b y c z
  have h := straight (X:=mass (node l x r)) (Y:=mass (node b y (node l x r)))
    (Z:=mass (node c z (node b y (node l x r)))) (B:=mass (node (node c z b) y l))
    (C:=mass (node c z b)) (by simp [mass]) (by simp [mass])
    (by simp only [mass]; omega) (by simp only [mass]; omega) (by simp only [mass]; omega)
  simp only [twice,put,pot,rank,path,List.append_assoc,List.cons_append,mass] at *
  grind


def plug (t : Tree) : List Frame → Tree
  | [] => t
  | f::fs => plug (put t f) fs

def splay (l : Tree) (x : Key) (r : Tree) : List Frame → Tree × Tree
  | [] => (l,r)
  | [f] => zig l x r f
  | f::g::fs =>
    let a := twice l x r f g
    splay a.1 x a.2 fs

theorem context (a b : Tree) (fs : List Frame) (e : mass a=mass b) (h : path a=path b) :
    mass (plug a fs)=mass (plug b fs) ∧ path (plug a fs)=path (plug b fs) ∧
    pot (plug a fs) + pot b = pot (plug b fs) + pot a := by
  induction fs generalizing a b with
  | nil => simp [plug,add_comm,e,h]
  | cons f fs ih =>
    obtain ⟨u,v,z⟩ := ih (put a f) (put b f)
      (by cases f <;> simp [put,mass,e]) (by cases f <;> simp [put,path,h])
    refine ⟨u,v,?_⟩
    simp only [plug]
    cases f <;> simp only [put,pot,rank,mass,e] at z ⊢ <;> omega

theorem access (l : Tree) (x : Key) (r : Tree) (fs : List Frame) :
    let t := node l x r
    let u := plug t fs
    let q := splay l x r fs
    let w := node q.1 x q.2
    mass w = mass u ∧ path w = path u ∧
      fs.length + pot w + 6*rank t ≤ pot u + 6*rank u + 1 := by
  match fs with
  | [] => simp [splay,plug]
  | [f] =>
    obtain ⟨e,h,v⟩ := once l x r f
    exact ⟨e,h,by simp only [splay,plug,List.length_singleton]; omega⟩
  | f::g::fs =>
    let a := twice l x r f g
    let b := node a.1 x a.2
    let c := put (put (node l x r) f) g
    obtain ⟨e,h,v⟩ := pair l x r f g
    obtain ⟨u,z,w⟩ := context b c fs e h
    obtain ⟨m,n,j⟩ := access a.1 x a.2 fs
    refine ⟨m.trans u,n.trans z,?_⟩
    change fs.length+1+1+pot _+6*rank _ ≤ pot (plug c fs)+6*rank (plug c fs)+1
    have B : rank b = rank c := congrArg (Nat.log 2) e
    have A : rank (plug b fs) = rank (plug c fs) := congrArg (Nat.log 2) u
    dsimp only [b,c,a] at *
    simp only [splay]
    omega

termination_by fs.length
def size : List Key → ℕ
  | [] => 0
  | x::s => x.side+1+size s
def bad : List Key → ℕ
  | [] => 0
  | x::s => bad s + if size s ≤ x.side+1 then 1 else 0

theorem combine (l r : List Key) : size (l++r) = size l + size r := by
  induction l <;> simp [size, *,add_assoc]

theorem weight (t : Tree) : size (path t) = mass t := by
  induction t <;> simp [path,size,mass,combine, *,add_assoc]

theorem credits (s : List Key) : bad s ≤ Nat.log 2 (size s)+1 := by
  induction s with
  | nil => simp [bad]
  | cons x s ih =>
    rw [bad,size]
    split
    next h =>
      by_cases q : size s=0
      · cases s with
        | nil => simp [bad]
        | cons y s => simp [size] at q
      have := gap (Nat.pos_of_ne_zero q) (y:=x.side+1+size s) (by omega)
      omega
    have := Nat.log_mono_right (b:=2) (show size s ≤ x.side+1+size s by omega)
    omega

theorem front (l a b : List Key) (h : size a=size b) :
    bad (l++a) + bad b = bad (l++b) + bad a := by
  induction l with
  | nil => simp [add_comm]
  | cons x l ih =>
    simp only [List.cons_append,bad,combine,h]
    omega

def credit (t : Tree) := pot t + 2*bad (path t)


structure Focus where
  l : Tree
  x : Key
  r : Tree
  up : List Frame

def input (s : Focus) := plug (node s.l s.x s.r) s.up
def left (s : Focus) := (splay s.l s.x s.r s.up).1
def right (s : Focus) := (splay s.l s.x s.r s.up).2
def top (s : Focus) := node (left s) s.x (right s)

theorem view (s : Focus) :
    mass (top s) = mass (input s) ∧ path (top s) = path (input s) ∧
    s.up.length + credit (top s) + 6*Nat.log 2 (s.x.side+1) ≤
      credit (input s) + 6*rank (input s) + 1 := by
  obtain ⟨a,b,c⟩ := access s.l s.x s.r s.up
  refine ⟨a,b,?_⟩
  have e := Nat.log_mono_right (b:=2)
    (show s.x.side+1 ≤ mass (node s.l s.x s.r) by simp only [mass]; omega)
  change path (top s) = path (input s) at b
  change s.up.length + pot (top s) + 6*Nat.log 2 (mass (node s.l s.x s.r)) ≤
    pot (input s)+6*rank (input s)+1 at c
  rw [credit,credit,b]
  omega

/-- Exchange a virtual child b for the old preferred suffix. -/
def key (s : Focus) (b : Tree) : Key :=
  ⟨s.x.name,s.x.side-mass b+mass (right s)⟩
def splice (s : Focus) (b : Tree) := node (left s) (key s b) b

theorem conserve (s : Focus) (b : Tree) (e : mass b ≤ s.x.side) :
    mass (splice s b) = mass (input s) ∧
    (key s b).side + mass b = s.x.side + mass (right s) ∧
    path (splice s b) = path (left s) ++ key s b :: path b ∧
    path (input s) = path (left s) ++ s.x :: path (right s) := by
  obtain ⟨u,v,_⟩ := view s
  exact ⟨by rw [← u]; simp only [splice,top,mass,key]; omega,
    by simp only [key]; omega,rfl,v.symm⟩

theorem adjustment (s : Focus) (b : Tree) (e : mass b ≤ s.x.side) :
    credit (splice s b) + credit (right s) +
        2*(if mass (right s) ≤ s.x.side+1 then 1 else 0) =
    credit (top s) + credit b + 2*(if mass b ≤ (key s b).side+1 then 1 else 0) := by
  have m := (conserve s b e).1.trans (view s).1.symm
  have w := (conserve s b e).2.1
  have t := front (path (left s)) (key s b::path b) (s.x::path (right s))
    (by simp only [size,weight]; omega)
  have y : rank (splice s b) = rank (top s) := congrArg (Nat.log 2) m
  simp only [bad,weight] at t
  unfold credit
  unfold splice top at y ⊢
  simp only [path,pot,y]
  omega

theorem splice_step (s : Focus) (b : Tree) (e : mass b ≤ s.x.side) :
    s.up.length+1 + credit (splice s b) + credit (right s) + 10*rank b ≤
      credit (input s)+credit b + 10*rank (input s) + (if mass b=0 then 4 else 0) := by
  obtain ⟨m,_,c⟩ := view s
  have t := adjustment s b e
  have l := (conserve s b e).2.1
  have h : s.x.side+1 ≤ mass (input s) := by
    rw [← m]; simp only [top,mass]; omega
  have u := Nat.log_mono_right (b:=2) (show mass b ≤ s.x.side+1 by omega)
  have v := Nat.log_mono_right (b:=2) h
  unfold rank at *
  by_cases z : mass b=0
  · split_ifs at t ⊢ <;> omega
  by_cases g : 2*mass b ≤ mass (input s)
  · have := gap (Nat.pos_of_ne_zero z) (y:=mass (input s)) (by omega)
    split_ifs at t ⊢ <;> omega
  simp only [top,mass] at m
  have f : mass (right s) ≤ s.x.side+1 := by omega
  have k : ¬ mass b ≤ (key s b).side+1 := by omega
  rw [ite_eq_left f,ite_eq_right k] at t
  omega


/-- Path-parent chain in root-to-target order. In each fragment
the focus is the parent of the next fragment's top vertex. In
the last fragment it is the queried vertex. -/
def expose : List Focus → Tree
  | [] => nil
  | s::ss => splice s (expose ss)

def valid : List Focus → Prop
  | [] => True
  | s::ss => mass (expose ss) ≤ s.x.side ∧ valid ss

def route : List Focus → List ℕ
  | [] => []
  | s::ss => (path (left s)).map Key.name ++ s.x.name :: route ss

def total : List Focus → ℕ
  | [] => 0
  | s::ss => credit (input s)+total ss

def detached : List Focus → ℕ
  | [] => 0
  | s::ss => credit (right s)+detached ss

def cost : List Focus → ℕ
  | [] => 0
  | s::ss => s.up.length+1+cost ss

theorem route_correct (ss : List Focus) : (path (expose ss)).map Key.name = route ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [expose,splice,path,List.map_append,List.map_cons,ih,key,route]

theorem expose_cost (ss : List Focus) (v : valid ss) :
    cost ss + detached ss + credit (expose ss) ≤ total ss + 10*rank (expose ss)+4 := by
  induction ss with
  | nil => simp [cost,detached,credit,expose,pot,path,bad,total]
  | cons s ss ih =>
    obtain ⟨u,w⟩ := v
    have z := splice_step s (expose ss) u
    have m : rank (expose (s::ss)) = rank (input s) :=
      congrArg (Nat.log 2) (conserve s _ u).1
    rw [m,expose,cost,detached,total]
    specialize ih w
    cases ss with
    | nil =>
      simp only [expose,mass,ite_true,rank,Nat.log_zero_right,credit,pot,path,bad] at z
      simp only [cost,detached,total,credit,rank,expose]
      omega
    | cons t ts =>
      have k : mass (expose (t::ts)) ≠ 0 := by simp [expose,splice,mass]
      rw [ite_eq_right k] at z
      omega

/-- Path aggregation is a monoid fold. Cache the two directions
for lazy reversal. -/
def aggregate {M : Type} [Monoid M] (f : ℕ → M) (t : Tree) :=
  (((path t).map Key.name).map f).prod

theorem query {M : Type} [Monoid M] (f : ℕ → M) (ss : List Focus) :
    aggregate f (expose ss) = ((route ss).map f).prod := by
  rw [aggregate,route_correct]

def reverse : Tree → Tree
  | nil => nil
  | node l x r => node (reverse r) x (reverse l)

theorem reroot (t : Tree) : path (reverse t) = (path t).reverse ∧
    mass (reverse t) = mass t ∧ pot (reverse t) = pot t := by
  induction t with
  | nil => simp [reverse,path]
  | node l x r a b =>
    have m : mass (reverse (node l x r)) = mass (node l x r) := by
      simp only [reverse,mass,a.2.1,b.2.1]; omega
    have u : rank (reverse (node l x r))=rank (node l x r) := congrArg (Nat.log 2) m
    rw [reverse] at u m ⊢
    exact ⟨by simp [path,a.1,b.1],m,by rw [pot,pot,u,a.2.2,b.2.2]; omega⟩

theorem reversal (t : Tree) : credit (reverse t) ≤ credit t + 2*(rank t+1) := by
  have h := credits (path (reverse t))
  obtain ⟨_,m,p⟩ := reroot t
  rw [weight,m] at h
  unfold credit rank
  rw [p]
  omega

/-- Linking places the second root after the last vertex of the
first path. A cut above the final vertex splits the left subtree
off it. Every operation below is on exposed paths. -/
def link (l : Tree) (x : Key) (t : Tree) := node l x t
def cut (l : Tree) (x : Key) := (l,node nil x nil)

theorem link_path (l : Tree) (x : Key) (t : Tree) :
    path (link l x t) = path (node l x nil) ++ path t ∧
    mass (link l x t) = mass (node l x nil)+mass t ∧
    credit (link l x t) ≤ credit (node l x nil) + credit t + 4*rank (link l x t)+2 := by
  have q := credits (path (link l x t))
  rw [weight] at q
  refine ⟨by simp [link,path],by simp [link,mass],?_⟩
  change bad (path (link l x t)) ≤ rank (link l x t)+1 at q
  simp only [link,credit,pot] at q ⊢
  omega

theorem cut_path (l : Tree) (x : Key) :
    path (cut l x).1 ++ path (cut l x).2 = path (node l x nil) ∧
    mass (cut l x).1 + mass (cut l x).2 = mass (node l x nil) ∧
    credit (cut l x).1 + credit (cut l x).2 ≤ credit (node l x nil) +
      4*rank (node l x nil)+4 := by
  refine ⟨rfl,by simp only [cut,mass]; omega,?_⟩
  have a := credits (path l)
  have b := credits (path (node nil x nil))
  rw [weight] at a b
  have v : rank l ≤ rank (node l x nil) :=
    Nat.log_mono_right (by simp only [mass]; omega)
  have w : rank (node nil x nil) ≤ rank (node l x nil) :=
    Nat.log_mono_right (by simp only [mass]; omega)
  change bad (path l) ≤ rank l+1 at a
  change bad (path (node nil x nil)) ≤ rank (node nil x nil)+1 at b
  simp only [cut,credit,pot]
  omega


def Rights (fs : List Frame) := ∀ f∈fs, ∃ l x, f = R l x

theorem endpoint (l : Tree) (x : Key) (fs : List Frame) (v : Rights fs) :
    (splay l x nil fs).2 = nil := by
  match fs with
  | [] => rfl
  | [f] =>
    obtain ⟨b,y,rfl⟩ := v f (by simp)
    rfl
  | f::g::fs =>
    obtain ⟨b,y,rfl⟩ := v f (by simp)
    obtain ⟨c,z,rfl⟩ := v g (by simp)
    exact endpoint (node (node c z b) y l) x fs
      (fun f e => v _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
termination_by fs.length

theorem locate (l : Tree) (x : Key) (r : Tree) (fs : List Frame) (v : Rights fs) :
    ∃ s : Focus, input s = plug (node l x r) fs ∧ right s=nil := by
  induction r generalizing l x fs with
  | nil => exact ⟨⟨l,x,nil,fs⟩,rfl,endpoint _ _ _ v⟩
  | node c y d _ ih =>
    apply ih c y (R l x::fs)
    intro f h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,_,rfl⟩
    exact v f h

/-- Expose and splay the path endpoint. All unaffected auxiliary
trees cancel from the potential. -/
theorem ready (ss : List Focus) (v : valid ss) (u : ss≠[]) :
    ∃ s : Focus, input s = expose ss ∧ right s=nil ∧
      (path (node (left s) s.x nil)).map Key.name = route ss ∧
      mass (node (left s) s.x nil) = mass (expose ss) ∧
      cost ss+s.up.length+detached ss+credit (node (left s) s.x nil) ≤
        total ss+16*rank (expose ss)+5 := by
  have e : ∃ s : Focus, input s=expose ss ∧ right s=nil := by
    cases ss with
    | nil => contradiction
    | cons t ts => exact locate (left t) (key t (expose ts)) (expose ts) [] (by simp [Rights])
  obtain ⟨s,h,j⟩ := e
  obtain ⟨a,b,d⟩ := view s
  rw [top,j,h] at a b d
  refine ⟨s,h,j,by rw [b,route_correct],a,?_⟩
  have := expose_cost ss v
  omega

/-- Abstract path operations on stable handles. Link takes disjoint
trees with the second represented root exposed, and cut takes a
non-root endpoint. Untouched trees are represented by the additive
frame F. -/
inductive Operation (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | exposePath (ss : List Focus) (F : ℕ) (v : valid ss) (size : mass (expose ss) ≤ n) :
      Operation n (F+total ss) (F+detached ss+credit (expose ss)) (cost ss+1)
  | focus (s : Focus) (F : ℕ) (size : mass (input s) ≤ n) :
      Operation n (F+credit (input s)) (F+credit (top s)) (s.up.length+1)
  | evert (t : Tree) (F : ℕ) (size : mass t ≤ n) :
      Operation n (F+credit t) (F+credit (reverse t)) 1
  | join (l : Tree) (x : Key) (t : Tree) (F : ℕ) (size : mass (link l x t) ≤ n) :
      Operation n (F+credit (node l x nil)+credit t) (F+credit (link l x t)) 1
  | split (l : Tree) (x : Key) (F : ℕ) (size : mass (node l x nil) ≤ n) :
      Operation n (F+credit (node l x nil)) (F+credit (cut l x).1+credit (cut l x).2) 1

theorem one {n p q c} (h : Operation n p q c) : c+q ≤ p+10*Nat.log 2 n+5 := by
  have mono (t : Tree) (e : mass t ≤ n) : rank t ≤ Nat.log 2 n := Nat.log_mono_right e
  cases h with
  | exposePath ss F v e => have := expose_cost ss v; have := mono _ e; omega
  | focus s F e => have := (view s).2.2; have := mono _ e; omega
  | evert t F e => have := reversal t; have := mono _ e; omega
  | join l x t F e => have := (link_path l x t).2.2; have := mono _ e; omega
  | split l x F e => have := (cut_path l x).2.2; have := mono _ e; omega

inductive Trace (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | stop (p : ℕ) : Trace n p p 0 0
  | step {p q r c a b : ℕ} : Operation n p q c → Trace n q r a b →
      Trace n p r (a+1) (c+b)

theorem amortized {n p q k w : ℕ} (h : Trace n p q k w) :
    w+q ≤ p+k*(10*Nat.log 2 n+5) := by
  induction h with
  | stop => simp
  | step a _ ih => have := one a; rw [Nat.succ_mul]; omega

def arcs : List ℕ → ℕ → ℕ → Prop
  | [] => fun _ _ => False
  | [_] => fun _ _ => False
  | x::y::ys => fun a b => (a=x ∧ b=y) ∨ arcs (y::ys) a b

def points (x : ℕ) (ys : List ℕ) (a b : ℕ) := a=x ∧ ys.head?=some b
def names (t : Tree) := (path t).map Key.name

theorem bridge (l : List ℕ) (x : ℕ) (r : List ℕ) (a b : ℕ) :
    arcs (l++x::r) a b ↔ arcs (l++[x]) a b ∨ points x r a b ∨ arcs r a b := by
  induction l with
  | nil =>
    cases r <;> simp [points,arcs,eq_comm]
  | cons c l ih =>
    cases l with
    | nil =>
      simp only [List.cons_append,List.nil_append,arcs,false_or,or_false] at ih ⊢
      tauto
    | cons d l =>
      simp only [List.cons_append,arcs] at ih ⊢
      tauto

/-- Solid edges on both paths together with the virtual edge have
exactly the same union after exchanging the preferred suffix. -/
theorem representation (s : Focus) (t : Tree) (v : mass t ≤ s.x.side) (a b : ℕ) :
    (arcs (names (input s)) a b ∨ points s.x.name (names t) a b ∨ arcs (names t) a b) ↔
      (arcs (names (splice s t)) a b ∨ points s.x.name (names (right s)) a b ∨
        arcs (names (right s)) a b) := by
  obtain ⟨_,_,l,r⟩ := conserve s t v
  simp only [names,l,r,List.map_append,List.map_cons,key]
  rw [bridge,bridge _ _ ((path t).map Key.name)]
  tauto

end AlgorithmAnalysis.DynamicPath
