module
public import AlgorithmAnalysis.DataStructures.TreeMatching

/-!
# Reconstructing a maximum matching

Number the root zero and the remaining vertices in preorder. Each boundary
state carries a function prepending its chosen edges to an output tail.
A transition stores a composition, so the final traversal only materializes
the winning choices.
-/
@[expose] public section
namespace AlgorithmAnalysis.TreeMatching
open Reroot Forest Measured

abbrev Edge := ℕ × ℕ

def edges : Forest → ℕ → ℕ → List Edge
  | nil, _, _ => []
  | cons l r, p, i => (p,i) :: (edges l i (i+1) ++ edges r p (i+1+size l))

/-- A selection in preorder, rooted at parent `p`, with next free index `i`. -/
inductive Pick : Forest → ℕ → ℕ → Bool → List Edge → Prop
  | nil {p i b} : Pick nil p i b []
  | skip {l r p i b x y} : Pick l i (i+1) true x → Pick r p (i+1+size l) b y →
      Pick (cons l r) p i b (x ++ y)
  | use {l r p i x y} : Pick l i (i+1) false x → Pick r p (i+1+size l) false y →
      Pick (cons l r) p i true ((p,i) :: (x ++ y))

def ends (xs : List Edge) := xs.flatMap fun e => [e.1, e.2]

theorem Pick.spec {t p i b xs} (a : Pick t p i b xs) (pi : p < i) :
    xs ⊆ edges t p i ∧ (ends xs).Nodup ∧
      ∀ u ∈ ends xs, (u = p ∧ b = true) ∨ (i ≤ u ∧ u < i + size t) := by
  induction a with
  | nil => simp [ends]
  | @skip l r p i b x y _ _ hl hr =>
    obtain ⟨xl,xd,xv⟩ := hl (by omega)
    obtain ⟨yr,yd,yv⟩ := hr (by omega)
    simp only [edges, ends, List.flatMap_append, List.nodup_append, size] at *
    refine ⟨List.Subset.trans (List.append_subset.mpr ⟨List.subset_append_of_subset_left _ xl, List.subset_append_of_subset_right _ yr⟩) (List.subset_cons_of_subset _ (List.Subset.refl _)),
      ⟨xd,yd,?_⟩,?_⟩
    · intro u hu v hv
      have := xv u hu
      have := yv v hv
      omega
    · intro u hu
      rcases List.mem_append.mp hu with h | h
      · have := xv u h
        right; omega
      · rcases yv u h with a | a
        · exact .inl a
        · right; omega
  | @use l r p i x y _ _ hl hr =>
    obtain ⟨xl,xd,xv⟩ := hl (by omega)
    obtain ⟨yr,yd,yv⟩ := hr (by omega)
    simp only [edges, ends, List.flatMap_append, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.nodup_append, size, Bool.false_eq_true, and_false, false_or] at *
    refine ⟨List.cons_subset_cons _ (List.append_subset.mpr ⟨List.subset_append_of_subset_left _ xl, List.subset_append_of_subset_right _ yr⟩),⟨?_,?_,xd,yd,?_⟩,?_⟩
    · simp only [List.mem_cons,List.mem_append,not_or]
      exact ⟨by omega,fun h => by have := xv p h; omega,fun h => by have := yv p h; omega⟩
    · rw [List.mem_append,not_or]
      exact ⟨fun h => by have := xv i h; omega,fun h => by have := yv i h; omega⟩
    · intro u hu v hv
      have := xv u hu
      have := yv v hv
      omega
    · intro u hu
      simp only [List.mem_cons,List.mem_append] at hu
      rcases hu with h|h|h|h
      · exact .inl ⟨h,trivial⟩
      · right; omega
      · have := xv u h
        right; omega
      · have := yv u h
        right; omega

structure Plan where
  count : ℕ
  emit : List Edge → List Edge

def Plan.Valid (z : Plan) (t : Forest) (p i : ℕ) (b : Bool) (k : ℕ) :=
  z.count = k ∧ (z.emit []).length = k ∧ Pick t p i b (z.emit []) ∧
  ∀ out, z.emit out = z.emit [] ++ out

def join (x y : Plan) : Plan := ⟨x.count+y.count, x.emit ∘ y.emit⟩

def pair (p i : ℕ) (x y : Plan) : Plan :=
  ⟨1+x.count+y.count, fun out => (p,i) :: x.emit (y.emit out)⟩

private theorem join_valid {l r p i b u v x y}
    (a : Plan.Valid x l i (i+1) true u) (d : Plan.Valid y r p (i+1+size l) b v) :
    (join x y).Valid (cons l r) p i b (u+v) := by
  obtain ⟨cx,lx,hx,ex⟩ := a
  obtain ⟨cy,ly,hy,ey⟩ := d
  simp only [Plan.Valid,join,Function.comp_apply,cx,cy,ex (y.emit []),List.length_append,lx,ly]
  exact ⟨trivial,trivial,.skip hx hy,fun out => by rw [ex (y.emit out),ey out,List.append_assoc]⟩

private theorem pair_valid {l r p i u v x y}
    (a : Plan.Valid x l i (i+1) false u) (d : Plan.Valid y r p (i+1+size l) false v) :
    (pair p i x y).Valid (cons l r) p i true (1+u+v) := by
  obtain ⟨cx,lx,hx,ex⟩ := a
  obtain ⟨cy,ly,hy,ey⟩ := d
  simp only [Plan.Valid,pair,cx,cy,ex (y.emit []),List.length_cons,List.length_append,lx,ly]
  exact ⟨trivial,by omega,.use hx hy,fun out => by rw [ex (y.emit out),ey out,List.cons_append,List.append_assoc]⟩

structure Options where
  next : ℕ
  blocked : Plan
  free : Plan

def choices : Forest → ℕ → ℕ → Measured Visit Options
  | nil,_,i => .pure ⟨i,⟨0,id⟩,⟨0,id⟩⟩
  | cons l r,p,i => (choices l i (i+1)).bind fun x =>
    (choices r p x.next).bind fun y =>
      let a := join x.free y.free
      let b := pair p i x.blocked y.blocked
      tick Visit ⟨y.next,join x.free y.blocked,if b.count ≤ a.count then a else b⟩

theorem choices_spec (t : Forest) (p i : ℕ) :
    let z := choices t p i
    z.cost = size t ∧ z.value.next = i+size t ∧
    z.value.blocked.Valid t p i false (matchDP t).value.1 ∧
    z.value.free.Valid t p i true (matchDP t).value.2 := by
  induction t generalizing p i with
  | nil => exact ⟨rfl,rfl,⟨rfl,rfl,.nil,fun _ => rfl⟩,⟨rfl,rfl,.nil,fun _ => rfl⟩⟩
  | cons l r hl hr =>
    obtain ⟨cl,nl,a,b⟩ := hl i (i+1)
    obtain ⟨cr,nr,c,d⟩ := hr p (i+1+size l)
    have skip := join_valid b d
    have use := pair_valid a c
    simp only [choices,Measured.bind,tick,nl,cl,cr,nr,size,matchDP]
    refine ⟨by omega,by omega,join_valid b c,?_⟩
    split
    · rename_i h
      rw [use.1,skip.1] at h
      rw [Nat.max_eq_left h]
      exact skip
    · rename_i h
      rw [use.1,skip.1] at h
      rw [Nat.max_eq_right (Nat.le_of_not_ge h)]
      exact use

def reconstruct (t : Forest) := (choices t 0 1).map (fun z => z.free.emit [])

theorem reconstruct_spec (t : Forest) :
    let z := reconstruct t
    z.cost = size t ∧ z.value ⊆ edges t 0 1 ∧ (ends z.value).Nodup ∧
    z.value.length = (matchDP t).value.2 ∧
    ∀ k, Matching t true k → k ≤ z.value.length := by
  obtain ⟨c,_,_,_,e,u,_⟩ := choices_spec t 0 1
  obtain ⟨sub,disj,_⟩ := u.spec (by decide)
  exact ⟨c,sub,disj,e,fun k h => le_trans ((match_spec t).2 true |>.2 k h) e.ge⟩

private theorem partition {xs a b : List Edge} (h : xs ⊆ a ++ b) :
    ∃ x y, xs.Perm (x ++ y) ∧ x ⊆ a ∧ y ⊆ b := by
  induction xs with
  | nil => exact ⟨[],[],.refl _,List.nil_subset _,List.nil_subset _⟩
  | cons e xs ih =>
    obtain ⟨x,y,r,l,s⟩ := ih (fun _ m => h (List.mem_cons_of_mem _ m))
    rcases List.mem_append.mp (h (List.mem_cons_self)) with i | i
    · exact ⟨e::x,y,r.cons _,List.cons_subset.mpr ⟨i,l⟩,s⟩
    · exact ⟨x,e::y,(r.cons _).trans List.perm_middle.symm,l,List.cons_subset.mpr ⟨i,s⟩⟩

private theorem perm_ends {x y : List Edge} (p : x.Perm y) :
    (ends x).Perm (ends y) := p.flatMap fun _ _ => .refl _

/-- Arbitrary orderings of disjoint tree edges satisfy the cardinality
recurrence. A blocked parent is unavailable to all its children. -/
theorem of_disjoint {t : Forest} {p i : ℕ} {b : Bool} {xs : List Edge}
    (sub : xs ⊆ edges t p i) (dj : (ends xs).Nodup) (h : p ∈ ends xs → b) :
    Matching t b xs.length := by
  induction t generalizing p i b xs with
  | nil =>
    have e := List.eq_nil_iff_forall_not_mem.mpr (fun _ hu => List.not_mem_nil (sub hu))
    subst xs; exact .nil
  | cons l r hl hr =>
    rw [edges] at sub
    by_cases m : (p,i) ∈ xs
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem m
      have perm : (u ++ (p,i)::v).Perm ((p,i)::(u++v)) := List.perm_middle
      have valid := (perm_ends perm).nodup dj
      have be : b = true := h ((perm_ends perm).symm.subset (by simp [ends]))
      subst b
      change (p :: i :: ends (u++v)).Nodup at valid
      rw [List.nodup_cons,List.mem_cons,not_or,List.nodup_cons] at valid
      obtain ⟨x,y,q,sx,sy⟩ := partition (a:=edges l i (i+1)) (b:=edges r p (i+1+size l))
        (xs:=u++v) (by
          intro e he
          rcases List.mem_cons.mp (sub (perm.symm.subset (List.mem_cons_of_mem _ he))) with rfl | hv
          · exfalso
            exact valid.1.2 (List.mem_flatMap.mpr ⟨_,he,by simp⟩)
          · exact hv)
      have d := (perm_ends q).nodup valid.2.2
      rw [show ends (x++y) = ends x ++ ends y by simp [ends], List.nodup_append] at d
      have pp : (ends x ++ ends y).Perm (ends (u++v)) := by simpa [ends] using perm_ends q.symm
      have left := hl (b:=false) sx d.1 (fun hu => absurd
        (pp.subset (List.mem_append_left _ hu)) valid.2.1)
      have right := hr (b:=false) sy d.2.1 (fun hu => absurd
        (pp.subset (List.mem_append_right _ hu)) valid.1.2)
      rw [perm.length_eq,List.length_cons,q.length_eq,List.length_append,
        show x.length + y.length + 1 = 1+x.length+y.length by omega]
      exact .use left right
    · obtain ⟨x,y,q,sx,sy⟩ := partition (a:=edges l i (i+1)) (b:=edges r p (i+1+size l))
        (xs:=xs) (by
          intro e he
          exact (List.mem_cons.mp (sub he)).resolve_left fun eq => m (eq ▸ he))
      have d := (perm_ends q).nodup dj
      rw [show ends (x++y) = ends x ++ ends y by simp [ends], List.nodup_append] at d
      have pp : (ends x ++ ends y).Perm (ends xs) := by simpa [ends] using perm_ends q.symm
      rw [q.length_eq,List.length_append]
      exact .skip (hl sx d.1 (fun _ => rfl)) (hr sy d.2.1
        (fun hu => h (pp.subset (List.mem_append_right _ hu))))

theorem maximum (t : Forest) (xs : List Edge) (sub : xs ⊆ edges t 0 1)
    (dj : (ends xs).Nodup) : xs.length ≤ (reconstruct t).value.length :=
  (reconstruct_spec t).2.2.2.2 _ (of_disjoint sub dj (fun _ => rfl))

end AlgorithmAnalysis.TreeMatching
