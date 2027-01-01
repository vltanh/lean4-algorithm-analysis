module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import Mathlib.Tactic.Linarith

/-! Lowlinks for a connected component of an undirected simple graph
in DFS order. A vertex is named by its reversed tree address. Each
non-tree edge occurs once in a row of its deeper endpoint. -/
@[expose] public section
namespace AlgorithmAnalysis.CutsDFS
open List
open scoped Classical
abbrev V := List ℕ
structure Tree where
  live : V → Prop
  row : V → List V
  root : live []
  parent : ∀ i x, live (i::x) → live x
  up : ∀ x, live x → ∀ y∈row x, y <:+ x ∧ y ≠ x ∧ y ≠ x.tail

variable {T : Tree} {x y v u a b : V} {i j : ℕ} {f : V → Prop}

theorem below (h : T.live y) (l : x <:+ y) : T.live x := by
  obtain ⟨z,rfl⟩ := l
  induction z with
  | nil => exact h
  | cons i z ih => exact ih (T.parent _ _ h)

def Edge (T : Tree) (x y : V) :=
  T.live x ∧ x ≠ [] ∧ (y=x.tail ∨ y∈T.row x)

theorem upper (e : Edge T x y) : y <:+ x ∧ y ≠ x := by
  obtain ⟨h,l,rfl|r⟩ := e
  · cases x with
    | nil => contradiction
    | cons i x => exact ⟨suffix_cons i x,by simp⟩
  exact ⟨(T.up x h y r).1,(T.up x h y r).2.1⟩

def Back (T : Tree) (x : V) (d : ℕ) :=
  ∃ a b, T.live a ∧ x <:+ a ∧ b∈T.row a ∧ b.length ≤ d

noncomputable def low (T : Tree) (x : V) :=
  Nat.find (show ∃ d, d=x.length ∨ Back T x d from ⟨_,.inl rfl⟩)

theorem witness (T : Tree) (x : V) :
    low T x=x.length ∨ Back T x (low T x) := Nat.find_spec (show ∃ d, d=x.length ∨ Back T x d from ⟨_,.inl rfl⟩)

theorem init (T : Tree) (x : V) : low T x ≤ x.length :=
  Nat.find_min' (show ∃ d, d=x.length ∨ Back T x d from ⟨_,.inl rfl⟩) (.inl rfl)

theorem reach (p : Back T x i) : low T x ≤ i :=
  Nat.find_min' (show ∃ d, d=x.length ∨ Back T x d from ⟨_,.inl rfl⟩) (.inr p)

theorem crossing (e : Edge T a b) (h : (i::x) <:+ a) (u : ¬(i::x) <:+ b) :
    b <:+ x ∧ (a=i::x ∧ b=x ∨ low T (i::x) ≤ b.length) := by
  have p := ((suffix_or_suffix_of_suffix (upper e).1 h).resolve_right u)
  have q := (suffix_cons_iff.mp p).resolve_left (fun z => u (z ▸ suffix_refl _))
  refine ⟨q,?_⟩
  rcases e.2.2 with rfl|r
  · cases a with
    | nil => exact (e.2.1 rfl).elim
    | cons j y =>
      have w := (suffix_cons_iff.mp h).resolve_right u
      cases w
      exact .inl ⟨rfl,rfl⟩
  exact .inr (reach ⟨_,_,e.1,h,r,le_rfl⟩)

def Closed (T : Tree) (v : V) (f : V → Prop) :=
  ∀ a b, Edge T a b → a≠v → b≠v → (f a ↔ f b)

theorem path (p : Closed T v f) (h : T.live y) (l : x <:+ y)
    (r : ¬(x <:+ v ∧ v <:+ y)) : f y ↔ f x := by
  obtain ⟨z,rfl⟩ := l
  induction z with
  | nil => rfl
  | cons i z ih =>
    have e : i::(z++x)≠v := by
      rintro rfl
      exact r ⟨(suffix_append z x).trans (suffix_cons _ _),suffix_refl _⟩
    have b : z++x≠v := by
      rintro rfl; exact r ⟨suffix_append _ _,suffix_cons _ _⟩
    exact (p _ _ ⟨h,by simp,.inl rfl⟩ e b).trans (ih (T.parent _ _ h)
      (fun w => r ⟨w.1,w.2.trans (suffix_cons _ _)⟩))

theorem towards (p : Closed T x f) (h : T.live y) (l : y <:+ x) (v : y≠x) :
    f y ↔ f [] := by
  apply path p h nil_suffix
  exact fun z => v (l.eq_of_length_le z.2.length_le)

theorem escape (p : Closed T x f) (h : low T (i::x)<x.length) :
    f (i::x) ↔ f [] := by
  obtain ⟨a,b,g,l,r,v⟩ := (witness T (i::x)).resolve_left (by simp; omega)
  have m := l.length_le
  simp only [length_cons] at m
  have z := T.up a g b r
  have s : b <:+ x := by
    rcases suffix_or_suffix_of_suffix z.1 l with u|u
    · exact (suffix_cons_iff.mp u).resolve_left (by rintro rfl; simp at v; omega)
    have := u.length_le; simp at this; omega
  have w : b≠x := by rintro rfl; omega
  have q := path p g l (fun o => by have := o.1.length_le; simp at this)
  exact q.symm.trans ((p a b ⟨g,by rintro rfl; simp at m,.inr r⟩
    (by rintro rfl; omega) w).trans (towards p (below g z.1) s w))


theorem barrier (h : x.length≤low T (i::x)) :
    Closed T x (fun y => i::x <:+ y) := by
  intro a b e _ w
  refine ⟨fun l => ?_,fun l => l.trans (upper e).1⟩
  by_contra z
  obtain ⟨r,g⟩ := crossing e l z
  exact w (r.eq_of_length_le (h.trans (g.resolve_left (fun q => w q.2))))

def Cut (T : Tree) (x : V) :=
  ∃ f, Closed T x f ∧ ∃ a b, T.live a ∧ T.live b ∧ a≠x ∧ b≠x ∧ f a ∧ ¬ f b

theorem child (h : x <:+ y) (z : y≠x) : ∃ i, i::x <:+ y := by
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => simp at z
  | cons i s ih =>
    by_cases w : s++x=x
    · rw [cons_append,w]; exact ⟨i,suffix_refl _⟩
    obtain ⟨j,q⟩ := ih w
    exact ⟨j,q.trans (suffix_cons _ _)⟩

theorem below_child (p : Closed T x f) (h : T.live y) (l : i::x <:+ y) :
    f y ↔ f (i::x) := path p h l (fun u => by have := u.1.length_le; simp at this)

theorem nonroot (z : x≠[]) :
    Cut T x ↔ ∃ i, T.live (i::x) ∧ x.length≤low T (i::x) := by
  constructor
  · rintro ⟨f,p,a,b,c,d,u,v,h,g⟩
    by_contra! q
    have eq (y : V) (t : T.live y) (w : y≠x) : f y ↔ f [] := by
      by_cases r : x <:+ y
      · obtain ⟨j,l⟩ := child r w
        exact (below_child p t l).trans (escape p (q j (below t l)))
      exact path p t nil_suffix (fun m => r m.2)
    exact g ((eq b d v).mpr ((eq a c u).mp h))
  rintro ⟨i,h,l⟩
  exact ⟨_,barrier l,i::x,[],h,T.root,by simp,z.symm,suffix_refl _,by simp⟩

theorem root : Cut T [] ↔ ∃ i j, T.live [i] ∧ T.live [j] ∧ i≠j := by
  constructor
  · rintro ⟨f,p,a,b,c,d,u,v,h,g⟩
    obtain ⟨i,e⟩ := child nil_suffix u
    obtain ⟨j,w⟩ := child nil_suffix v
    refine ⟨i,j,below c e,below d w,?_⟩
    rintro rfl
    exact g ((below_child p d w).mpr ((below_child p c e).mp h))
  rintro ⟨i,j,h,l,z⟩
  exact ⟨_,barrier (Nat.zero_le (low T [i])),[i],[j],h,l,by simp,by simp,suffix_refl _,
    fun u => z (by simpa using u.eq_of_length rfl)⟩

def Bridge (T : Tree) (x y : V) :=
  ∃ f : V → Prop, f x ∧ ¬f y ∧ ∀ a b, Edge T a b → (a≠x ∨ b≠y) → (f a ↔ f b)

theorem bridge : Bridge T (i::x) x ↔ x.length<low T (i::x) := by
  constructor
  · rintro ⟨f,h,z,r⟩
    by_contra! e
    obtain ⟨a,b,g,l,t,c⟩ := (witness T (i::x)).resolve_left (by simp; omega)
    have down (u : V) (m : T.live u) (q : i::x <:+ u) : f u := by
      obtain ⟨d,rfl⟩ := q
      induction d with
      | nil => exact h
      | cons j d ih =>
        apply (r _ _ ⟨m,by simp,.inl rfl⟩ (.inl (by
          intro p; have := congrArg List.length p; simp at this; omega))).mpr
        exact ih (T.parent _ _ m)
    have A := T.up a g b t
    have B : b <:+ x := by
      rcases suffix_or_suffix_of_suffix A.1 l with p|p
      · exact (suffix_cons_iff.mp p).resolve_left (by rintro rfl; simp at c; omega)
      have := p.length_le; simp at this; omega
    have up (u : V) (m : T.live u) (q : u <:+ x) : f u ↔ f [] := by
      induction u with
      | nil => rfl
      | cons j u ih =>
        have t := q.length_le
        simp at t
        exact (r _ _ ⟨m,by simp,.inl rfl⟩ (.inl (by rintro e; simp at e; rw [e.2] at t; omega))).trans
          (ih (T.parent _ _ m) ((suffix_cons _ _).trans q))
    have e' := r _ _ ⟨g,A.1.length_le |> fun _ => by
      intro v; subst a; simp at l,.inr t⟩ (by
        by_cases u : a=i::x
        · exact .inr (by subst a; exact A.2.2)
        exact .inl u)
    exact z ((up x (below (below g l) (suffix_cons i x)) (suffix_refl _)).mpr
      ((up b (below g A.1) B).mp (e'.mp (down a g l))))
  intro e
  refine ⟨fun a => i::x <:+ a,suffix_refl _,by intro v; have := v.length_le; simp at this,?_⟩
  intro a b h l
  refine ⟨fun m => ?_,fun q => q.trans (upper h).1⟩
  by_contra z
  obtain ⟨u,t⟩ := crossing h m z
  exact e.not_ge ((t.resolve_left (by tauto)).trans u.length_le)


/-- If the lower endpoint is removed, the upper endpoint is
connected to its parent-side representative. -/
def view (v : V) (f : V → Prop) (x : V) := if x=v then f x.tail else f x

theorem edge_view (p : Closed T v f) (e : Edge T x y) (l : y≠v) : view v f x ↔ f y := by
  unfold view
  split
  next r =>
    subst v
    have h := upper e
    have c := towards p (below e.1 h.1) h.1 l
    cases x with
    | nil => exact (e.2.1 rfl).elim
    | cons i x => exact (towards p (T.parent _ _ e.1) (suffix_cons i x) (by simp)).trans c.symm
  next u => exact p _ _ e u l

/-- Two edges are in one block iff no deletion of a single vertex
separates their surviving endpoints. Arguments name deeper endpoints. -/
def Block (T : Tree) (x y : V) :=
  ∀ v f, Closed T v f → (view v f x ↔ view v f y)

noncomputable def label (T : Tree) : V → V
  | [] => []
  | i::x => if x.length ≤ low T (i::x) then i::x else label T x

theorem linked (h : T.live x) (p : Closed T v f) :
    view v f x ↔ view v f (label T x) := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [label]
    split
    · rfl
    next z =>
      apply Iff.trans _ (ih (T.parent _ _ h))
      by_cases w : x=v
      · subst v
        have q := escape p (lt_of_not_ge z)
        cases x with
        | nil => simp at z
        | cons j y =>
          have d := towards p (T.parent _ _ (T.parent _ _ h)) (suffix_cons j y) (by simp)
          simpa [view] using q.trans d.symm
      exact (edge_view p ⟨h,by simp,.inl rfl⟩ w).trans (by simp [view,w])

theorem representative (T : Tree) (z : x≠[]) :
    ∃ j y, label T x=j::y ∧ y.length≤low T (j::y) ∧ j::y <:+ x := by
  induction x with
  | nil => contradiction
  | cons i x ih =>
    rw [label]
    split
    next p => exact ⟨_,_,rfl,p,suffix_refl _⟩
    next p =>
      obtain ⟨j,y,e,b,h⟩ := ih (by rintro rfl; simp at p)
      exact ⟨_,_,e,b,h.trans (suffix_cons i x)⟩

theorem block_label (h : T.live x) (g : T.live y) (l : x≠[]) (r : y≠[]) :
    Block T x y ↔ label T x=label T y := by
  have direction (a b : V) (z : a≠[]) (u : T.live a) (v : T.live b) (e : Block T a b) :
      label T a <:+ label T b := by
    obtain ⟨j,d,q,w,_⟩ := representative T z
    let f := fun t => j::d <:+ t
    have p : Closed T d f := barrier w
    have m : view d f (label T a) := by rw [q]; simp [view,f]
    have k := (linked v p).mp ((e d f p).mp ((linked u p).mpr m))
    rw [q]
    unfold view at k
    split at k
    next c =>
      rw [c] at k
      have t := List.IsSuffix.length_le k
      simp at t; omega
    exact k
  constructor
  · intro e
    have w := direction x y l h g e
    exact w.eq_of_length_le (direction y x r g h (fun _ _ p => (e _ _ p).symm)).length_le
  intro e _ _ p
  exact (linked h p).trans (by rw [e]; exact (linked g p).symm)

/-- One postorder row scan and a minimum over the child returns
are sufficient to compute the subtree low value. -/
def fold (z : ℕ) : List ℕ → ℕ
  | [] => z
  | a::t => min a (fold z t)

theorem min_spec (a b : ℕ) (s : List ℕ) :
    a ≤ fold b s ↔ a≤b ∧ ∀ i∈s, a≤i := by
  induction s <;> simp_all [fold,le_min_iff]; tauto

noncomputable def compute (T : Tree) (x : V) (s : List ℕ) :=
  fold x.length (((T.row x).map List.length) ++ s.map fun i => low T (i::x))

theorem postorder (h : T.live x) (s : List ℕ) (e : ∀ i, i∈s ↔ T.live (i::x)) :
    compute T x s=low T x := by
  have eq (d : ℕ) : d≤compute T x s ↔ d≤x.length ∧
      (∀ y∈T.row x, d≤y.length) ∧ (∀ i∈s, d≤low T (i::x)) := by
    simp only [compute,min_spec,List.forall_mem_append,List.forall_mem_map]
  apply le_antisymm
  · obtain ⟨p,q,r⟩ := (eq _).mp le_rfl
    rcases witness T x with l|⟨a,b,g,v,u,t⟩
    · omega
    by_cases z : a=x
    · subst a; exact (q _ u).trans t
    obtain ⟨i,m⟩ := child v z
    exact (r _ ((e _).mpr (below g m))).trans (reach ⟨a,b,g,m,u,t⟩)
  apply (eq _).mpr
  refine ⟨init _ _,fun y u => reach ⟨x,y,h,suffix_refl _,u,le_rfl⟩,fun i _ => ?_⟩
  rcases witness T (i::x) with l|⟨a,b,g,v,u,t⟩
  · rw [l]; exact (init T x).trans (by simp)
  exact reach ⟨a,b,g,(suffix_cons i x).trans v,u,t⟩


theorem other (e : Edge T x y) (z : y≠x.tail) : ¬Bridge T x y := by
  rintro ⟨f,h,g,r⟩
  have u (w : V) (l : T.live w) : f w ↔ f [] := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have b : i::w≠x ∨ w≠y := by
        by_cases q : i::w=x
        · exact .inr (by subst x; exact z.symm)
        exact .inl q
      exact (r _ _ ⟨l,by simp,.inl rfl⟩ b).trans (ih (T.parent _ _ l))
  exact g ((u y (below e.1 (upper e).1)).mpr ((u x e.1).mp h))

inductive Walk (T : Tree) (v a : V) : V → Prop
  | start : Walk T v a a
  | up {x y : V} : Walk T v a x → Edge T x y → x≠v → y≠v → Walk T v a y
  | down {x y : V} : Walk T v a y → Edge T x y → x≠v → y≠v → Walk T v a x

theorem connected : Walk T v a b ↔ ∀ f, Closed T v f → (f a ↔ f b) := by
  constructor
  · intro h f p
    induction h with
    | start => rfl
    | up _ e x y ih => exact ih.trans (p _ _ e x y)
    | down _ e x y ih => exact ih.trans (p _ _ e x y).symm
  intro q
  exact (q (Walk T v a) (fun _ _ e x y => ⟨fun h => .up h e x y,fun h => .down h e x y⟩)).mp .start

/-- A row contains downward tree edges (the child list) and upward
non-tree edges. These own the push and the eventual pop. Both
adjacency occurrences are charged to this unique owner. -/
structure Row where
  children : List ℕ
  back : List V

def edges (r : Row) := r.children.length + r.back.length
def charges (r : Row) :=
  2 + 2 * edges r + (r.back.map List.length ++ r.children).length + edges r + edges r

def cost (rs : List Row) := (rs.map charges).sum

theorem scans (rs : List Row) :
    cost rs = 2*rs.length + 5*(rs.map edges).sum := by
  unfold cost
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,charges,List.length_append,
      List.length_map,edges]
    omega

theorem report (h : T.live (i::x)) (l : T.live (j::y)) :
    (Bridge T (i::x) x ↔ x.length < low T (i::x)) ∧
    (Block T (i::x) (j::y) ↔ label T (i::x) = label T (j::y)) ∧
    (x≠[] → (Cut T x ↔ ∃ k, T.live (k::x) ∧ x.length ≤ low T (k::x))) ∧
    (Cut T [] ↔ ∃ k m, T.live [k] ∧ T.live [m] ∧ k≠m) :=
  ⟨bridge,block_label h l (by simp) (by simp),nonroot,root⟩
end AlgorithmAnalysis.CutsDFS
