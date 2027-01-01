module
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-! Complete symmetric metrics. A tree is given in a growth order,
each edge attaching a fresh vertex to the current set. Doubling is
implemented by splicing an out-and-back step at a visited endpoint. -/
@[expose] public section
namespace AlgorithmAnalysis.MetricTours
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := List (V × V)
structure Metric (V : Type) where
  d : V → V → ℚ
  diag : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

variable (g : Metric V)
def price (es : Edges V) := (es.map fun e => g.d e.1 e.2).sum
def walk (x : V) : List V → V → ℚ
  | [], y => g.d x y
  | a::l,y => g.d x a + walk a l y

def cycle : List V → ℚ
  | [] => 0
  | x::xs => walk g x xs x

def all (l : List V) := ∀ x, x ∈ l
def tour (l : List V) := l.Nodup ∧ all l

inductive Grow : List V → Edges V → Prop
  | done {s} (h : all s) : Grow s []
  | link {s x y es} (old : x ∈ s) (fresh : y ∉ s) (more : Grow (y::s) es) :
      Grow s ((x,y)::es)

def Minimum (r : V) (t : Edges V) :=
  Grow [r] t ∧ ∀ u, Grow [r] u → price g t ≤ price g u

def path (x : V) : List V → Edges V
  | [] => []
  | y::l => (x,y)::path y l

omit [DecidableEq V] in
theorem path_tree {x : V} {s l : List V} (old : x ∈ s) (nd : l.Nodup)
    (fresh : ∀ y ∈ l, y ∉ s) (full : ∀ y, y ∈ s ∨ y ∈ l) : Grow s (path x l) := by
  induction l generalizing x s with
  | nil => exact .done (by intro y; simpa using full y)
  | cons y l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    apply Grow.link old (fresh y (by simp))
    refine ih (by simp) b ?_ ?_
    · intro z hz
      have w := fresh z (by simp [hz])
      have ne : z ≠ y := by rintro rfl; contradiction
      simp [w,ne]
    · intro z
      simpa only [List.mem_cons,or_left_comm,or_assoc,or_comm] using full z

omit [DecidableEq V] in
theorem tree_bound (r : V) (t : Edges V) (mst : Minimum g r t) (l : List V)
    (h : tour (r::l)) : price g t ≤ cycle g (r::l) := by
  have u := List.nodup_cons.mp h.1
  have a : Grow [r] (path r l) := by
    apply path_tree (by simp) u.2
    · intro y hy
      simp only [List.mem_singleton]
      rintro rfl; exact u.1 hy
    · intro y; simpa using h.2 y
  refine (mst.2 _ a).trans ?_
  suffices ∀ x, price g (path x l) ≤ walk g x l r from this _
  clear h a u mst
  induction l with
  | nil => intro x; simpa [price,path,walk] using g.nonneg x r
  | cons y l ih =>
    intro x
    change g.d x y + price g (path y l) ≤ g.d x y + walk g y l r
    exact add_le_add_right (ih y) _

omit [DecidableEq V] in
theorem first (x y z : V) (l : List V) :
    walk g x l z ≤ g.d x y + walk g y l z := by
  cases l with
  | nil => exact g.triangle x y z
  | cons a l => simp only [walk]; linarith [g.triangle x y a]

omit [DecidableEq V] in
theorem last (x y z : V) (l : List V) :
    walk g x l z ≤ walk g x l y + g.d y z := by
  induction l generalizing x with
  | nil => exact g.triangle x y z
  | cons a l ih => simp only [walk]; linarith [ih a]

omit [DecidableEq V] in
theorem cut {l u : List V} (s : l.Sublist u) (x y : V) :
    walk g x l y ≤ walk g x u y := by
  induction s generalizing x with
  | slnil => exact le_rfl
  | @cons l u a s ih => exact (ih x).trans (first g x a y u)
  | @cons_cons l u a s ih =>
    simp only [walk]
    exact add_le_add_right (ih a) _

omit [DecidableEq V] in
theorem cycle_cut {l u : List V} (s : l.Sublist u) : cycle g l ≤ cycle g u := by
  induction s with
  | slnil => exact le_rfl
  | @cons l u a s ih =>
    apply ih.trans
    cases u with
    | nil => simp [cycle,walk,g.diag]
    | cons b t =>
      simp only [cycle,walk]
      linarith [last g b a b t]
  | @cons_cons l u a s ih => exact cut g s a a

def shortcut (r : V) (l : List V) := r :: ((l.filter (· != r)).dedup)

theorem shorten (r : V) (l : List V) (ok : all (r::l)) :
    tour (shortcut r l) ∧ cycle g (shortcut r l) ≤ walk g r l r := by
  refine ⟨⟨by simp [shortcut,List.nodup_dedup],?_⟩,cut g
    ((List.dedup_sublist _).trans List.filter_sublist) r r⟩
  intro x
  by_cases e : x=r
  · simp [shortcut,e]
  · have m : x ∈ l := by simpa [e] using ok x
    simp [shortcut,e,m]


def detour (x y a : V) (l : List V) : List V :=
  if a=x then y::a::l else
    match l with
    | [] => []
    | b::t => b::detour x y b t
termination_by l

theorem splice (x y a b : V) (l : List V) (h : x ∈ a::l) :
    (∀ z, z ∈ a::detour x y a l ↔ z=y ∨ z ∈ a::l) ∧
    walk g a (detour x y a l) b = walk g a l b + 2*g.d x y ∧
    (detour x y a l).length = l.length + 2 := by
  induction l generalizing a with
  | nil =>
    have e : x=a := by simpa using h
    subst a
    rw [detour]
    simp only [ite_true,walk,List.mem_cons,List.length_cons]
    exact ⟨fun _ => by tauto,by linarith [g.symm x y],trivial⟩
  | cons c l ih =>
    rw [detour]
    split
    next eq =>
      subst a
      simp only [walk,List.mem_cons,List.length_cons]
      exact ⟨fun _ => by tauto,by linarith [g.symm x y],trivial⟩
    next ne =>
      obtain ⟨m,u,v⟩ := ih c (by simpa only [List.mem_cons, Ne.symm ne,false_or] using h)
      refine ⟨fun z => ?_,?_,?_⟩
      · rw [List.mem_cons,m,List.mem_cons (b := a)]
        tauto
      · simp only [walk,u]; linarith
      · simp [v]

def doubled (r : V) (l : List V) : Edges V → List V
  | [] => l
  | (x,y)::t => doubled r (detour x y r l) t

theorem circuit (r : V) (s l : List V) (t : Edges V) (h : Grow s t)
    (seen : ∀ x ∈ s, x ∈ r::l) :
    all (r::doubled r l t) ∧
    walk g r (doubled r l t) r = walk g r l r + 2*price g t ∧
    (doubled r l t).length = l.length + 2*t.length := by
  induction h generalizing l with
  | done h =>
    exact ⟨fun x => seen x (h x),by simp [doubled,price],by simp [doubled]⟩
  | @link s x y es old fresh more ih =>
    obtain ⟨m,u,v⟩ := splice g x y r r l (seen x old)
    have a (z : V) (hz : z ∈ y::s) : z ∈ r::detour x y r l := by
      rw [m]
      exact (List.mem_cons.mp hz).imp_right (seen z)
    obtain ⟨p,q,e⟩ := ih _ a
    rw [doubled]
    refine ⟨p,?_,?_⟩
    · rw [q,u]
      simp only [price,List.map_cons,List.sum_cons]
      linarith
    · rw [e,v,List.length_cons]; omega

def doubleTree (r : V) (t : Edges V) := shortcut r (doubled r [] t)

theorem twice (r : V) (t : Edges V) (mst : Minimum g r t) (opt : List V)
    (valid : tour (r::opt)) :
    tour (doubleTree r t) ∧ (doubled r [] t).length = 2*t.length ∧
      cycle g (doubleTree r t) ≤ 2*cycle g (r::opt) := by
  obtain ⟨a,b,c⟩ := circuit g r [r] [] t mst.1 (by simp)
  obtain ⟨p,q⟩ := shorten g r _ a
  simp only [walk,g.diag,zero_add,List.length_nil] at b c
  exact ⟨p,c,q.trans (by rw [b]; linarith [tree_bound g r t mst opt valid])⟩


def endpoints (t : Edges V) := t.flatMap fun e => [e.1,e.2]
def odd (t : Edges V) :=
  (endpoints t).dedup.filter fun x => (endpoints t).count x % 2 == 1

def Perfect (s : List V) (m : Edges V) := (endpoints m).Perm s
def MinimumMatching (s : List V) (m : Edges V) :=
  Perfect s m ∧ ∀ u, Perfect s u → price g m ≤ price g u

def pairs : List V → Edges V
  | x::y::l => (x,y)::pairs l
  | _ => []

omit [DecidableEq V] in
theorem degree_sum (t : Edges V) : (endpoints t).length = 2*t.length := by
  induction t with
  | nil => rfl
  | cons e l ih => simp [endpoints] at *; omega

omit [DecidableEq V] in
theorem exact_pairs (l : List V) (h : l.length%2=0) : endpoints (pairs l) = l := by
  match l with
  | [] => rfl
  | [x] => simp at h
  | x::y::l =>
    change x::y::endpoints (pairs l) = _
    rw [exact_pairs l (by simp only [List.length_cons] at h; omega)]

omit [DecidableEq V] in
theorem alternating (x z : V) (l : List V) (h : l.length%2=1) :
    price g (pairs (x::l)) + price g (pairs (l++[z])) = walk g x l z := by
  match l with
  | [] => simp at h
  | [y] => simp [pairs,price,walk]
  | y::u::l =>
    have a := alternating u z l (by simp only [List.length_cons] at h; omega)
    change g.d x y + price g (pairs (u::l)) + (g.d y u + price g (pairs (l++[z]))) =
      g.d x y + (g.d y u + walk g u l z)
    linarith

omit [DecidableEq V] in
theorem matching_bound (s : List V) (m : Edges V) (best : MinimumMatching g s m)
    (l : List V) (p : l.Perm s) : 2*price g m ≤ cycle g l := by
  have par : l.length%2 = 0 := by
    rw [p.length_eq,← best.1.length_eq,degree_sum]
    omega
  have a := best.2 (pairs l) (by unfold Perfect; rwa [exact_pairs _ par])
  cases l with
  | nil =>
    have e : price g (pairs ([] : List V)) = 0 := rfl
    rw [cycle]
    linarith
  | cons x l =>
    have q : (l ++ [x]).Perm s := List.perm_append_comm.trans p
    have b := best.2 (pairs (l++[x])) (by
      unfold Perfect
      rw [exact_pairs _ (by simp [List.length_cons] at *; omega)]
      exact q)
    have e := alternating g x x l (by rw [List.length_cons] at par; omega)
    rw [cycle]
    linarith

theorem half (t m : Edges V) (best : MinimumMatching g (odd t) m)
    (opt : List V) (valid : tour opt) : 2*price g m ≤ cycle g opt := by
  let l := opt.filter fun x => decide (x ∈ odd t)
  have nd : (odd t).Nodup := List.Nodup.filter _ (List.nodup_dedup _)
  have p : l.Perm (odd t) := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ valid.1) nd).mpr
    intro x
    simp [valid.2 x]
  exact (matching_bound g _ _ best l p).trans (cycle_cut g List.filter_sublist)

/-- An undirected Euler circuit certificate consists of a permutation
of the edge instances and an orientation for each step. -/
inductive Orients : Edges V → Edges V → Prop
  | nil : Orients [] []
  | keep {x y a b} (p : Orients a b) : Orients ((x,y)::a) ((x,y)::b)
  | flip {x y a b} (p : Orients a b) : Orients ((x,y)::a) ((y,x)::b)

def Circuit (r : V) (es : Edges V) (l : List V) :=
  all (r::l) ∧ ((es = [] ∧ l = []) ∨
    ∃ a, a.Perm es ∧ Orients a (path r (l++[r])))

omit [DecidableEq V] in
theorem weight (r : V) (es : Edges V) (l : List V) (w : Circuit r es l) :
    walk g r l r = price g es := by
  have o (a b : Edges V) (p : Orients a b) : price g b = price g a := by
    induction p with
    | nil => rfl
    | keep p ih => simp [price] at *; exact ih
    | @flip x y a b p ih => simp [price,g.symm y x] at *; exact ih
  have c (x : V) (u : List V) : walk g x u r = price g (path x (u++[r])) := by
    induction u generalizing x with
    | nil => simp [walk,price,path]
    | cons y u ih => simp [walk,ih,price,path]
  rcases w.2 with ⟨rfl,rfl⟩|⟨a,p,q⟩
  · simp [walk,price,g.diag]
  rw [c,o _ _ q]
  exact (p.map _).sum_eq

theorem christofides (r : V) (t m : Edges V) (mst : Minimum g r t)
    (best : MinimumMatching g (odd t) m) (l opt : List V) (w : Circuit r (t++m) l)
    (valid : tour (r::opt)) :
    tour (shortcut r l) ∧ 2*cycle g (shortcut r l) ≤ 3*cycle g (r::opt) := by
  obtain ⟨p,q⟩ := shorten g r l w.1
  have a := weight g r _ _ w
  have e : price g (t++m) = price g t + price g m := by simp [price]
  exact ⟨p,by linarith [tree_bound g r t mst opt valid,half g t m best _ valid]⟩

end AlgorithmAnalysis.MetricTours
