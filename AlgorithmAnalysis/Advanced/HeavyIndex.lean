module
public import AlgorithmAnalysis.Advanced.HeavyOrder
public import AlgorithmAnalysis.Advanced.ChainQueries

/-!
# From child lists to heavy-light path products

The first traversal supplies sizes. Moving the largest child to the
front makes heavy edges consecutive in the second preorder. A forward
pass propagates chain heads. The resulting arrays implement the index
used by ordered segment-tree queries.
-/
@[expose] public section
namespace AlgorithmAnalysis.HeavyOrder
open Lifting SubtreeIndex Measured
variable {n : ℕ} {p : Row n} {d : Fin n → ℕ} {r x y : Fin n} {a : Times n} {row : Rows n}

abbrev Sequence (n : ℕ) := List (Entry (Fin n))

def visit (row : Rows n) (r : Fin n) :=
  ((traverse row n [r] 0).reprice Cell 1).map fun z => z.emit []

def order (r : Fin n) (es : Sequence n) : ℕ → Fin n :=
  let indices := (es.map Entry.key).toArray
  fun i => indices[i]?.getD r

structure Numbered (p : Row n) (r : Fin n) (row : Rows n)
    (es : Sequence n) (a : Times n) : Prop where
  tour : Tour p a
  size : es.length = n
  all : ∀ x, x ∈ es.map Entry.key
  inverse : ∀ x, order r es (a.enter x) = x
  sorted : (es.map Entry.key).Pairwise fun x y => a.enter x < a.enter y
  consecutive : ∀ x y, (row x).head? = some y → a.enter y = a.enter x + 1

theorem visit_spec (h : Rooted p d r) (ok : RowsOf p r row) :
    let z := visit row r
    z.cost = n ∧ (stamp z.value).cost = n ∧
    Numbered p r row z.value (unpack (stamp z.value).value) := by
  obtain ⟨s,c,_,_⟩ := traverse_spec (row:=row) (fun x => n - (d x + 1)) (by
    intro x y e
    obtain ⟨rfl,ne⟩ := (ok.1 x y).mp e
    have := (h.zero _).not.mpr ne
    have := h.depth_lt y
    rw [h.step]; omega) (xs:=[r]) n (fun x _ => by have := h.depth_lt x; omega) 0
  let es := (visit row r).value
  have eq : (visit row r).cost = es.length := by
    simp only [visit,Measured.map,Measured.reprice,one_mul,c]; rfl
  have nd : (es.map Entry.key).Nodup :=
    distinct_rows h ok.1 ok.2 s (by simp) (m:=d r) (by simp)
  have all (x : Fin n) : x ∈ es.map Entry.key :=
    (s.keys x).mpr ⟨r,by simp,(rows_ancestor h ok.1).mpr (root_ancestor h x)⟩
  have len : es.length = n := by
    have perm : (es.map Entry.key).Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
        fun x => iff_of_true (all x) (List.mem_finRange _)
    simpa using perm.length_eq
  obtain ⟨sc,sv⟩ := stamp_spec es
  have te : unpack (stamp es).value = times es := by
    unfold unpack times
    simp only [sv]
  have hit (e : Entry (Fin n)) (m : e ∈ es) : (times es).enter e.key = e.lo := by
    simp only [times,byEntry]
    cases f : es.find? (fun a => a.key == e.key) with
    | none => have := List.find?_eq_none.mp f e m; simp at this
    | some u =>
      have eq := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd
        u (List.mem_of_find?_eq_some f) e m (by simpa using List.find?_some f)
      rw [eq]
      rfl
  refine ⟨eq.trans len,sc.trans len,?_⟩
  change Numbered p r row es (unpack (stamp es).value)
  rw [te]
  refine ⟨from_rows h ok.1 s nd,len,all,?_,?_,?_⟩
  · intro x
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp (all x)
    rw [hit e m]
    obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp m
    have b' : es[j].lo = j := s.address b
    simp [order,b',b]
  · have eq : es.map (fun x => (times es).enter x.key) = es.map Entry.lo :=
      List.map_inj_left.mpr hit
    rw [List.pairwise_map]
    apply (List.pairwise_map (R:=fun i j : ℕ => i < j)
      (f:=fun x : Entry (Fin n) => (times es).enter x.key)).mp
    rw [eq,show es.map Entry.lo = _ from s.numbered]
    exact List.pairwise_lt_range'
  · intro x y front
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp (all x)
    obtain ⟨f,m',rfl,eq⟩ := first s m front
    rw [hit _ m',hit _ m,eq]

def chain (row : Rows n) (p : Row n) (a : Times n) (v : Vector ℕ n) (x : Fin n) :=
  if (row (p x)).head? = some x then v[(p x).val] else a.enter x

/-- The input order is reversed so the recursive tail computes the
earlier vertices first. -/
def heads (row : Rows n) (p : Row n) (a : Times n) :
    List (Fin n) → Measured Cell (Vector ℕ n)
  | [] => .pure (Vector.ofFn a.enter)
  | x::xs => (heads row p a xs).bind fun v => tick Cell (v.set x.val (chain row p a v x))

theorem heads_spec (t : Tour p a)
    (xs : List (Fin n)) (sorted : xs.Pairwise (fun x y => a.enter y < a.enter x)) :
    let z := heads row p a xs
    z.cost = xs.length ∧ (∀ u, z.value[u.val] ≤ a.enter u) ∧
    ∀ u ∈ xs, z.value[u.val] = chain row p a z.value u := by
  induction xs with
  | nil => simp [heads,Measured.pure]
  | cons x xs ih =>
    obtain ⟨hi,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨c,le,eq⟩ := ih tail
    simp only [heads,tick,Measured.bind,c,List.length_cons,Vector.getElem_set,Fin.val_inj]
    refine ⟨trivial,fun u => ?_,fun u m => ?_⟩
    · split
      · subst u
        unfold chain
        split
        · exact (le (p x)).trans (t.monotone ⟨1,rfl⟩)
        · exact le_rfl
      · exact le _
    · rcases List.mem_cons.mp m with rfl|m
      · simp only [chain,Vector.getElem_set,Fin.val_inj,↓reduceIte]
        split_ifs <;> rfl
      · have before := hi _ m
        have prev := t.monotone (show ancestor p u (p u) from ⟨1,rfl⟩)
        have a1 : x ≠ u := by rintro rfl; omega
        have a2 : x ≠ p u := by rintro rfl; omega
        simp only [ite_eq_right a1,eq _ m,chain,Vector.getElem_set,Fin.val_inj,ite_eq_right a2]

structure Result (n : ℕ) where
  atVertex : Times n
  index : ChainQueries.Index

def make (row : Rows n) (p : Row n) (r : Fin n) (initial : Times n) :=
  (visit row r).bind fun es =>
  (stamp es).bind fun v =>
    let a := unpack v
    let keys := es.map Entry.key
    let inv := order r es
    (heads row p a keys.reverse).map fun w =>
      (⟨a,⟨fun i => w[(inv i).val], fun i => a.enter (p (inv i)),fun i => width initial (inv i)⟩⟩ :
        Result n)

structure Correct (p : Row n) (r : Fin n) (z : Result n) : Prop where
  tour : Tour p z.atVertex
  pos : ∀ x, 0 < z.index.count (z.atVertex.enter x)
  bound : ∀ x, z.index.count (z.atVertex.enter x) ≤ n
  lower : ∀ x, z.index.top (z.atVertex.enter x) ≤ z.atVertex.enter x
  step : ∀ x, x ≠ r →
    let u := z.atVertex.enter (p x)
    let v := z.atVertex.enter x
    z.index.up v = u ∧
      ((v = u+1 ∧ z.index.top v = z.index.top u ∧ z.index.count v < z.index.count u) ∨
       (u < v ∧ z.index.top v = v ∧ 1+z.index.count v + z.index.count v ≤ z.index.count u))

theorem make_spec (h : Rooted p d r) (t : Tour p a) (ok : RowsOf p r row)
    (big : ∀ x y, (row x).head? = some y → ∀ u ∈ row x, width a u ≤ width a y) :
    (make row p r a).cost = 3*n ∧ Correct p r (make row p r a).value := by
  obtain ⟨vc,sc,cs⟩ := visit_spec h ok
  let es := (visit row r).value
  let tour := unpack (stamp es).value
  obtain ⟨hc,hi,eq⟩ := heads_spec (row:=row) cs.tour _ (List.pairwise_reverse.mpr cs.sorted)
  rw [List.length_reverse,List.length_map,cs.size] at hc
  refine ⟨by simp only [make,Measured.bind,Measured.map,hc,vc,sc]; omega,cs.tour,?_,?_,?_,?_⟩
  · intro x
    change 0 < width a (order r es (tour.enter x))
    rw [show order r es (tour.enter x) = x from cs.inverse x,width]
    exact Nat.sub_pos_of_lt (t.inside _)
  · intro x
    exact (Nat.sub_le _ _).trans (t.bound _)
  · intro x
    simp only [make,Measured.bind,Measured.map,cs.inverse]
    exact hi _
  · intro x ne
    simp only [make,Measured.bind,Measured.map,cs.inverse]
    have m := (ok.1 (p x) x).mpr ⟨rfl,ne⟩
    have e := eq x (List.mem_reverse.mpr (cs.all x))
    rw [chain] at e
    refine ⟨trivial,?_⟩
    by_cases head : (row (p x)).head? = some x
    · rw [ite_eq_left head] at e
      exact Or.inl ⟨cs.consecutive _ _ head,e,(adjacent h t ne).2⟩
    · rw [ite_eq_right head] at e
      refine .inr ⟨(adjacent h cs.tour ne).1,e,?_⟩
      cases u : row (p x) with
      | nil => simp [u] at m
      | cons y ys =>
        have front : (row (p x)).head? = some y := by rw [u]; rfl
        obtain ⟨py,ny⟩ := (ok.1 _ _).mp (show y ∈ row (p x) from by simp [u])
        have diff : x ≠ y := by rintro rfl; contradiction
        have := big _ _ front x m
        have := room h t ne ny py.symm diff
        omega

def build (row : Rows n) (p : Row n) (r : Fin n) :=
  (preorder row r).bind fun a => (heavyRows a row).bind fun ys => make ys p r a

theorem build_spec (h : Rooted p d r) (ok : RowsOf p r row) :
    let z := build row p r
    Correct p r z.value ∧ z.cost = 5*n + ∑ x, ((row x).length-1) ∧ z.cost ≤ 6*n-1 := by
  obtain ⟨t,c⟩ := preorder_spec h ok.1 ok.2
  obtain ⟨v,c',b,l⟩ := heavyRows_spec (preorder row r).value ok
  obtain ⟨c'',e⟩ := make_spec h t v l
  refine ⟨e,?_⟩
  simp only [build,Measured.bind,c,c'',c'] at b ⊢
  constructor <;> omega

variable {α : Type} {out : Result n} {labels : Fin n → α} {s : Fin n}

/-- Labels on a nonempty descending path, in parent-to-child order. -/
inductive Branch (p : Row n) (r s : Fin n) (labels : Fin n → α) : Fin n → List α → Prop
  | here : Branch p r s labels s [labels s]
  | more {x ys} : x ≠ r → Branch p r s labels (p x) ys →
      Branch p r s labels x (ys ++ [labels x])

theorem branch (h : Rooted p d r) (above : ancestor p x s) (labels : Fin n → α) :
    ∃ ys, Branch p r s labels x ys := by
  have e := (h.ancestor_depth above).2
  generalize d x - d s = k at e
  induction k generalizing x with
  | zero =>
    change x = s at e
    subst s
    exact ⟨_,.here⟩
  | succ i ih =>
    by_cases root : x = r
    · subst x
      rw [Function.iterate_fixed h.root] at e
      subst s
      exact ⟨_,.here⟩
    rw [Function.iterate_succ_apply] at e
    obtain ⟨ys,b⟩ := ih (x:=p x) ⟨_,e⟩ e
    exact ⟨_,.more root b⟩

theorem Correct.route (ok : Correct p r out) {vs route : List α}
    (layout : ∀ v, vs[out.atVertex.enter v]? = some (labels v))
    (path : Branch p r s labels x route) :
    ∃ k, ChainQueries.Route out.index vs (out.atVertex.enter s) (out.atVertex.enter x)
      k route := by
  induction path with
  | here =>
    obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp (layout s)
    rw [← e]
    exact ⟨0,.start (ok.lower s) (ok.pos s) b⟩
  | @more x ys ne _ ih =>
    obtain ⟨k,start⟩ := ih
    have lx := layout x
    obtain ⟨up,⟨next,same,lt⟩|⟨lt,top,big⟩⟩ := ok.step x ne
    · have q := ok.pos x
      rw [next] at up same lt lx q ⊢
      obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp lx
      rw [← e]
      exact ⟨k,.heavy start up same q lt b⟩
    · obtain ⟨b,e⟩ := List.getElem?_eq_some_iff.mp lx
      rw [← e]
      exact ⟨_,.light start lt up top _ le_rfl big (ok.pos x) b⟩

theorem product [Monoid α] (ok : Correct p r out) {height} {tree : SegmentTree.Tree α}
    (valid : SegmentTree.Valid height tree)
    (layout : ∀ v, (SegmentTree.values tree)[out.atVertex.enter v]? = some (labels v))
    {route : List α} (path : Branch p r s labels x route) :
    let z := ChainQueries.solve out.index (out.atVertex.enter s) height tree (out.atVertex.enter x)
    z.1 = route.prod ∧ z.2 ≤ Nat.log 2 (n+1) * (2*height+1) := by
  obtain ⟨_,w⟩ := ok.route layout path
  obtain ⟨val,_,cost⟩ := ChainQueries.path_product _ _ valid w
  exact ⟨val,cost.trans (Nat.mul_le_mul_right _ (Nat.log_mono_right (Nat.succ_le_succ (ok.bound s))))⟩

end AlgorithmAnalysis.HeavyOrder
