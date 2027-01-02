module
public import AlgorithmAnalysis.Graphs.Traversal.Lifting
public import AlgorithmAnalysis.DataStructures.SubtreeIndex

/-! Interval and parent-map views of a rooted tree. The interval view
can be built from adjacency by `SubtreeIndex.traverse`. -/
@[expose] public section
namespace AlgorithmAnalysis.Lifting
open SubtreeIndex
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y z : Fin n}

structure Times (n : ℕ) where
  enter : Fin n → ℕ
  leave : Fin n → ℕ

structure Tour (p : Row n) (a : Times n) : Prop where
  bound : ∀ x, a.leave x ≤ n
  contains : ∀ x y, ancestor p y x ↔ a.enter x ≤ a.enter y ∧ a.enter y < a.leave x

variable {a : Times n}

theorem Tour.inside (t : Tour p a) (x : Fin n) : a.enter x < a.leave x :=
  ((t.contains x x).mp ⟨0,rfl⟩).2

theorem Tour.lt (t : Tour p a) (x : Fin n) : a.enter x < n :=
  (t.inside x).trans_le (t.bound x)

theorem Tour.inj (t : Tour p a) (h : Rooted p d r) : Function.Injective a.enter := by
  intro u v e
  exact h.antisymm ((t.contains v u).mpr ⟨e.ge,e.symm ▸ t.inside v⟩)
    ((t.contains u v).mpr ⟨e.le,e ▸ t.inside u⟩)

theorem Tour.monotone (t : Tour p a) (b : ancestor p x y) : a.enter y ≤ a.enter x :=
  ((t.contains y x).mp b).1

theorem Tour.between (t : Tour p a) (c : ancestor p x z) (l : a.enter z ≤ a.enter y)
    (u : a.enter y ≤ a.enter x) : ancestor p y z :=
  (t.contains _ _).mpr ⟨l,u.trans_lt ((t.contains _ _).mp c).2⟩

theorem Rooted.parent_iff (h : Rooted p d r) :
    x ≠ r ∧ ancestor p (p x) y ↔ ancestor p x y ∧ x ≠ y := by
  constructor
  · rintro ⟨ne,g⟩
    have step : ancestor p x (p x) := ⟨1,rfl⟩
    refine ⟨step.trans g,?_⟩
    rintro rfl
    have eq := congrArg d (h.antisymm step g)
    have := (h.zero x).not.mpr ne
    rw [h.step] at eq
    omega
  · rintro ⟨⟨k,rfl⟩,ne⟩
    cases k with
    | zero => exact absurd rfl ne
    | succ k =>
      refine ⟨?_,⟨k,(Function.iterate_succ_apply ..).symm⟩⟩
      rintro rfl
      exact ne (Function.iterate_fixed h.root _).symm

theorem Rooted.chain (h : Rooted p d r) (u : ancestor p z x) (v : ancestor p z y) :
    ancestor p x y ∨ ancestor p y x := by
  rcases le_total (d x) (d y) with e | e
  · right
    obtain ⟨b,l⟩ := h.ancestor_depth v
    exact ⟨_,by rw [← l]; exact h.align u e b⟩
  · left
    obtain ⟨b,l⟩ := h.ancestor_depth u
    exact ⟨_,by rw [← l]; exact h.align v e b⟩

theorem Lowest.above {w} (c : Lowest p x y z) :
    ancestor p z w ↔ ancestor p x w ∧ ancestor p y w :=
  ⟨fun h => ⟨c.1.trans h,c.2.1.trans h⟩,fun ⟨u,v⟩ => c.2.2 _ u v⟩

theorem root_ancestor (h : Rooted p d r) (x : Fin n) : ancestor p x r := ⟨_,h.hit _⟩

theorem rows_ancestor (h : Rooted p d r) {row : Fin n → List (Fin n)}
    (arcs : ∀ x y, y ∈ row x ↔ p y = x ∧ y ≠ r) :
    Reach row x y ↔ ancestor p y x := by
  constructor
  · intro q
    induction q with
    | self => exact ⟨0,rfl⟩
    | next e _ ih => exact ih.trans ⟨1,((arcs _ _).mp e).1⟩
  · rintro ⟨j,rfl⟩
    induction j generalizing y with
    | zero => exact .self
    | succ j ih =>
      by_cases e : y = r
      · subst y
        rw [Function.iterate_fixed h.root]
        exact .self
      rw [Function.iterate_succ_apply]
      have reach : ∀ {x z : Fin n}, Reach row x z → y ∈ row z → Reach row x y := by
        intro x z q
        induction q with
        | self => exact fun m => .next m .self
        | next m _ hi => exact fun k => .next m (hi k)
      exact reach (ih (y:=p y)) ((arcs _ _).mpr ⟨rfl,e⟩)

def byEntry (es : List (Entry (Fin n))) (x : Fin n) :=
  (es.find? (fun e => e.key == x)).getD ⟨x,0,0⟩

def times (es : List (Entry (Fin n))) : Times n :=
  ⟨fun x => (byEntry es x).lo,fun x => (byEntry es x).hi⟩

theorem from_rows (h : Rooted p d r) {row : Fin n → List (Fin n)}
    (arcs : ∀ x y, y ∈ row x ↔ p y = x ∧ y ≠ r)
    {t es} (s : Layout row [r] t 0 es) (tree : (es.map Entry.key).Nodup) :
    Tour p (times es) := by
  have found (x : Fin n) : byEntry es x ∈ es ∧ (byEntry es x).key = x := by
    have mem : x ∈ es.map Entry.key :=
      (s.keys x).mpr ⟨r,by simp,(rows_ancestor h arcs).mpr (root_ancestor h x)⟩
    obtain ⟨e,m,w⟩ := List.mem_map.mp mem
    unfold byEntry
    cases f : es.find? (fun a => a.key == x) with
    | none => have := List.find?_eq_none.mp f e m; simp [w] at this
    | some y => exact ⟨List.mem_of_find?_eq_some f,by simpa using List.find?_some f⟩
  constructor
  · intro x
    have b : es.length ≤ n := by
      simpa using List.Nodup.length_le_card tree
    have := (s.bounds (found x).1).2.2
    change (byEntry es x).hi ≤ n
    omega
  · intro x y
    have eq := s.subtree tree (found x).1 (found y).1
    rw [(found x).2,(found y).2,rows_ancestor h arcs] at eq
    exact eq

theorem distinct_rows (h : Rooted p d r) {row : Fin n → List (Fin n)}
    (arcs : ∀ x y, y ∈ row x ↔ p y = x ∧ y ≠ r) (distinct : ∀ x, (row x).Nodup)
    {xs t i es} (s : Layout row xs t i es) (nd : xs.Nodup)
    {m : ℕ} (base : ∀ x ∈ xs, d x = m) : (es.map Entry.key).Nodup := by
  have step : ∀ x y, y ∈ row x → d y = d x + 1 := by
    intro x y e
    obtain ⟨rfl,ne⟩ := (arcs x y).mp e
    have := (h.zero _).not.mpr ne
    rw [h.step]; omega
  induction s generalizing m with
  | nil => simp
  | @cons x xs l r i a b sl sr hl hr =>
    obtain ⟨na,nb⟩ := List.nodup_cons.mp nd
    have dx := base x List.mem_cons_self
    have tail := fun y v => base y (List.mem_cons_of_mem _ v)
    have foreign {z} (m : z ∈ b.map Entry.key) (an : ancestor p z x) : False := by
      obtain ⟨y,u,q⟩ := (sr.keys _).mp m
      have eq : d x = d y := dx.trans (tail y u).symm
      have a1 := (h.ancestor_depth an).2
      have a2 := (h.ancestor_depth ((rows_ancestor h arcs).mp q)).2
      rw [eq,a2] at a1
      exact na (a1 ▸ u)
    simp only [List.map_cons,List.map_append,List.nodup_cons,List.mem_append,not_or,
      List.nodup_append]
    refine ⟨⟨?_,fun u => foreign u ⟨0,rfl⟩⟩,hl (distinct _) (step x),hr nb tail,?_⟩
    · intro u
      obtain ⟨y,v,q⟩ := (sl.keys _).mp u
      have := (h.ancestor_depth ((rows_ancestor h arcs).mp q)).1
      have := step _ _ v
      omega
    · intro z u w v eq
      subst w
      obtain ⟨y,hy,a⟩ := (sl.keys _).mp u
      exact foreign v ((rows_ancestor h arcs).mp (.next hy a))

open Measured

def stamp : List (Entry (Fin n)) → Measured Cell (Vector (ℕ × ℕ) n)
  | [] => .pure (Vector.replicate n (0,0))
  | x::xs => (stamp xs).bind fun t => tick Cell (t.set x.key.val (x.lo,x.hi))

def unpack (v : Vector (ℕ × ℕ) n) : Times n :=
  ⟨fun i => v[i.val].1,fun i => v[i.val].2⟩

theorem stamp_spec (es : List (Entry (Fin n))) :
    (stamp es).cost = es.length ∧ ∀ x, (stamp es).value[x.val] =
      ((byEntry es x).lo,(byEntry es x).hi) := by
  induction es with
  | nil => simp [stamp,Measured.pure,byEntry]
  | cons e es ih =>
    simp only [stamp,Measured.bind,tick,ih.1,List.length_cons]
    refine ⟨trivial,fun x => ?_⟩
    rw [Vector.getElem_set]
    by_cases eq : e.key = x
    · subst x
      simp [byEntry]
    · have ne : e.key.val ≠ x.val := fun q => eq (Fin.ext q)
      simp [ne,ih.2,byEntry,eq]

/-- Build parent-map intervals by visiting the original child lists,
then scattering the endpoint pairs by vertex label. -/
def preorder (row : Fin n → List (Fin n)) (r : Fin n) :=
  ((traverse row n [r] 0).reprice Cell 1).bind fun z =>
    (stamp (z.emit [])).map unpack

theorem preorder_spec (h : Rooted p d r) {row : Fin n → List (Fin n)}
    (arcs : ∀ x y, y ∈ row x ↔ p y = x ∧ y ≠ r) (distinct : ∀ x, (row x).Nodup) :
    Tour p (preorder row r).value ∧ (preorder row r).cost = 2*n := by
  obtain ⟨s,c,_,_⟩ := traverse_spec (row:=row) (fun x => n - (d x + 1)) (by
    intro x y e
    obtain ⟨rfl,ne⟩ := (arcs x y).mp e
    have := (h.zero _).not.mpr ne
    have := h.depth_lt y
    rw [h.step]; omega) (xs:=[r]) n (fun x _ => by have := h.depth_lt x; omega) 0
  let es := (traverse row n [r] 0).value.emit []
  have nd : (es.map Entry.key).Nodup :=
    distinct_rows h arcs distinct s (by simp) (m:=d r) (by simp)
  have len : es.length = n := by
    have perm : (es.map Entry.key).Perm (List.finRange n) := by
      apply List.perm_ext_iff_of_nodup nd (List.nodup_finRange n) |>.mpr
      intro x
      refine iff_of_true ?_ (List.mem_finRange _)
      exact (s.keys x).mpr ⟨r,by simp,(rows_ancestor h arcs).mpr (root_ancestor h x)⟩
    simpa using perm.length_eq
  obtain ⟨sc,sv⟩ := stamp_spec es
  have eq : unpack (stamp es).value = times es := by
    unfold unpack times
    simp only [sv]
  change (traverse row n [r] 0).cost = es.length at c
  simp only [preorder,Measured.reprice,Measured.bind,Measured.map,one_mul,c]
  change Tour p (unpack (stamp es).value) ∧ es.length + (stamp es).cost = _
  rw [eq,sc,len,Nat.two_mul]
  exact ⟨from_rows h arcs s nd,rfl⟩

end AlgorithmAnalysis.Lifting
