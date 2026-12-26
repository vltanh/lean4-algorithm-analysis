module
public import AlgorithmAnalysis.Graphs.Traversal.Rank
public import AlgorithmAnalysis.Core.Cost

/-! # Depth-first forests with postorder and precise work -/

@[expose] public section
namespace AlgorithmAnalysis.Postorder
open Bucket Search
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

structure State (n : ℕ) where
  tag : V n → Option (V n)
  order : List (V n)
inductive Request (n : ℕ)
  | visit (root v : V n)
  | finish (v : V n)
inductive Event | pop

def run (a : Row n) : ℕ → List (Request n) → State n → Measured Event (State n)
  | 0, _, s => Measured.pure s
  | _ + 1, [], s => Measured.pure s
  | k+1, e::l, s =>
    (Measured.mk () 1).bind fun _ =>
      match e with
      | .finish x => run a k l {s with order := x::s.order}
      | .visit r x =>
        if (s.tag x).isSome then run a k l s
        else run a k ((a x).map (.visit r) ++ .finish x :: l)
          {s with tag := Function.update s.tag x (some r)}

def work (a : Row n) := 2*n + ((List.finRange n).map fun x => (a x).length).sum
def forest (a : Row n) (roots : List (V n)) :=
  run a (work a) (roots.map fun r => .visit r r) ⟨fun _ => none, []⟩

def order (a : Row n) := (forest a (List.finRange n)).value.order

namespace Proof

open Request

variable {a : Row n} {roots : List (V n)} {s : State n}
  {l : List (Request n)} {x y r : V n} {e : Request n}
  {tag next : V n → Option (V n)}

/-- Each undiscovered vertex reserves a finish request and a scan of its row. -/
def reserve (a : Row n) (tag : V n → Option (V n)) :=
  ∑ x, if tag x = none then 1 + (a x).length else 0

theorem spend (a : Row n) (h : tag x = none) (r : V n) :
    reserve a (Function.update tag x (some r)) + (1 + (a x).length) = reserve a tag := by
  open Finset in
    unfold reserve
    rw [← sum_erase_add _ _ (mem_univ x),
      ← sum_erase_add _ (fun z => if tag z = none then 1 + (a z).length else 0) (mem_univ x)]
    simp only [Function.update_self, reduceCtorEq, h, ↓reduceIte, add_zero]
    congr 1
    exact sum_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]

def active : List (Request n) → List (V n)
  | [] => []
  | .finish x :: l => x :: active l
  | .visit _ _ :: l => active l

theorem active_children (r : V n) (vs : List (V n)) (l : List (Request n)) :
    active (vs.map (.visit r) ++ l) = active l := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem active_roots (roots : List (V n)) :
    active (roots.map fun r => visit r r) = [] := by
  induction roots with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Each pending vertex is reachable from its enclosing ancestors. Visits
with different roots occur in the same order as those roots. -/
def Tasks (a : Row n) (roots : List (V n)) : List (Request n) → Prop
  | [] => True
  | .finish x :: l => (∀ z ∈ active l, Path a z x) ∧ Tasks a roots l
  | .visit r x :: l =>
    Path a r x ∧ (∀ z ∈ active l, Path a z x) ∧
    (∀ u v, visit u v ∈ l → roots.idxOf r ≤ roots.idxOf u) ∧ Tasks a roots l

theorem roots_tasks (rs : List (V n))
    (ok : rs.Pairwise (fun x y => roots.idxOf x ≤ roots.idxOf y)) :
    Tasks a roots (rs.map fun r => visit r r) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨le, rest⟩ := List.pairwise_cons.mp ok
    refine ⟨.root, by simp [active_roots], ?_, ih rest⟩
    intro u v h
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
    cases eq
    exact le _ hw

theorem Tasks.children (h : Tasks a roots (visit r x :: l))
    (vs : List (V n)) (sub : vs ⊆ a x) :
    Tasks a roots (vs.map (.visit r) ++ finish x :: l) := by
  obtain ⟨p, anc, le, tail⟩ := h
  induction vs with
  | nil => exact ⟨anc, tail⟩
  | cons v vs ih =>
    have edge := sub List.mem_cons_self
    refine ⟨p.step edge, ?_, ?_, ih (fun _ e => sub (List.mem_cons_of_mem _ e))⟩
    · intro z hz
      change z ∈ active (vs.map (.visit r) ++ finish x :: l) at hz
      simp only [active_children, active, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact .step .root edge
      · exact (anc z hz).step edge
    · intro u y hy
      rcases List.mem_append.mp hy with hv | ht
      · obtain ⟨w, _, eq⟩ := List.mem_map.mp hv
        cases eq
        exact le_rfl
      · rcases List.mem_cons.mp ht with bad | m
        · cases bad
        · exact le _ _ m

def Settled (roots : List (V n)) (tag : V n → Option (V n)) (x r : V n) :=
  ∃ u, tag x = some u ∧ roots.idxOf u ≤ roots.idxOf r

def Offer (roots : List (V n)) (tag : V n → Option (V n)) (l : List (Request n)) (x r : V n) :=
  Settled roots tag x r ∨ ∃ u, visit u x ∈ l ∧ roots.idxOf u ≤ roots.idxOf r

/-- A scanned arc must reach a tagged vertex or schedule its visit before
the tail of the arc finishes. -/
def Due (roots : List (V n)) (tag : V n → Option (V n)) (l : List (Request n)) (x y r : V n) :=
  Settled roots tag y r ∨ ∃ p t, l = p ++ finish x :: t ∧ Offer roots tag p y r

/-- A pop leaves existing assignments intact and honors a visit by the
time it transfers control to the next request. -/
structure Pop (roots : List (V n)) (tag next : V n → Option (V n)) (e : Request n) : Prop where
  keep : ∀ v u, tag v = some u → next v = some u
  take : ∀ u v, e = visit u v → Settled roots next v u

theorem Pop.settled (p : Pop roots tag next e) (h : Settled roots tag y r) :
    Settled roots next y r := by
  obtain ⟨u, eq, le⟩ := h
  exact ⟨u, p.keep _ _ eq, le⟩

theorem Pop.offer (p : Pop roots tag next e) (more : List (Request n))
    (h : Offer roots tag (e :: l) y r) : Offer roots next (more ++ l) y r := by
  rcases h with done | ⟨u, mem, le⟩
  · exact .inl (p.settled done)
  rcases List.mem_cons.mp mem with eq | m
  · obtain ⟨t, ht, lt⟩ := p.take _ _ eq.symm
    exact .inl ⟨t, ht, lt.trans le⟩
  · exact .inr ⟨u, List.mem_append_right _ m, le⟩

theorem Pop.due (p : Pop roots tag next e) (more : List (Request n))
    (h : Due roots tag (e :: l) x y r) : Due roots next (more ++ l) x y r := by
  rcases h with done | ⟨q, t, eq, ok⟩
  · exact .inl (p.settled done)
  cases q with
  | nil =>
    rcases ok with done | ⟨u, bad, _⟩
    · exact .inl (p.settled done)
    · cases bad
  | cons f q =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact .inr ⟨more ++ q, t, (List.append_assoc ..).symm, p.offer more ok⟩

structure Inv (a : Row n) (roots : List (V n)) (l : List (Request n)) (s : State n) : Prop where
  tasks : Tasks a roots l
  unique : (active l ++ s.order).Nodup
  seen : ∀ v, s.tag v ≠ none ↔ v ∈ active l ++ s.order
  origin : ∀ v u, s.tag v = some u → Path a u v
  early : ∀ v u, s.tag v = some u → ∀ w y, visit w y ∈ l → roots.idxOf u ≤ roots.idxOf w
  starts : ∀ v, Offer roots s.tag l v v
  edges : ∀ v u, s.tag v = some u → ∀ y ∈ a v, Due roots s.tag l v y u

theorem initial (a : Row n) (h : roots.Perm (List.finRange n)) :
    Inv a roots (roots.map fun r => visit r r) ⟨fun _ => none, []⟩ := by
  have nd := h.symm.nodup (List.nodup_finRange n)
  constructor
  · apply roots_tasks
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [nd.idxOf_getElem i hi, nd.idxOf_getElem j hj]
    exact lt.le
  · simp [active_roots]
  · simp [active_roots]
  · simp
  · simp
  · intro v
    exact .inr ⟨v, List.mem_map.mpr ⟨v, h.mem_iff.mpr (List.mem_finRange _), rfl⟩, le_rfl⟩
  · simp

theorem Inv.leave (I : Inv a roots (finish x :: l) s) :
    Inv a roots l {s with order := x :: s.order} := by
  have p : Pop roots s.tag s.tag (finish x) := ⟨fun _ _ h => h, by simp⟩
  have perm : (active l ++ x :: s.order).Perm (active (finish x :: l) ++ s.order) :=
    List.perm_middle
  exact ⟨I.tasks.2, perm.symm.nodup I.unique, fun v => (I.seen v).trans perm.mem_iff.symm,
    I.origin, fun v u h w y m => I.early v u h w y (List.mem_cons_of_mem _ m),
    fun v => p.offer [] (I.starts v), fun v u h y m => p.due [] (I.edges v u h y m)⟩

theorem Inv.stale (I : Inv a roots (visit r x :: l) s) (h : (s.tag x).isSome) :
    Inv a roots l s := by
  obtain ⟨u, eq⟩ := Option.isSome_iff_exists.mp h
  have p : Pop roots s.tag s.tag (visit r x) := by
    refine ⟨fun _ _ e => e, ?_⟩
    rintro _ _ h
    cases h
    exact ⟨_, eq, I.early _ _ eq _ _ List.mem_cons_self⟩
  exact ⟨I.tasks.2.2.2, I.unique, I.seen, I.origin,
    fun v u e w y m => I.early v u e w y (List.mem_cons_of_mem _ m),
    fun v => p.offer [] (I.starts v), fun v u e y m => p.due [] (I.edges v u e y m)⟩

theorem Inv.fresh (I : Inv a roots (visit r x :: l) s) (h : s.tag x = none) :
    Inv a roots ((a x).map (.visit r) ++ finish x :: l)
      {s with tag := Function.update s.tag x (some r)} := by
  let f := Function.update s.tag x (some r)
  let more := (a x).map (.visit r) ++ [finish x]
  have eq : more ++ l = (a x).map (.visit r) ++ finish x :: l := by simp [more]
  have p : Pop roots s.tag f (visit r x) := by
    constructor
    · intro v u e
      have ne : v ≠ x := by rintro rfl; simp [h] at e
      exact (Function.update_of_ne ne _ _).trans e
    · intro u v he
      cases he
      exact ⟨r, Function.update_self .., le_rfl⟩
  have split (v u) (e : f v = some u) : (v = x ∧ u = r) ∨ s.tag v = some u := by
    by_cases ne : v = x
    · subst v
      exact .inl ⟨rfl, (Option.some.inj ((Function.update_self x (some r) s.tag).symm.trans e)).symm⟩
    · exact .inr ((Function.update_of_ne ne _ _).symm.trans e)
  have later (w y) (m : visit w y ∈ (a x).map (.visit r) ++ finish x :: l) :
      roots.idxOf r ≤ roots.idxOf w := by
    rcases List.mem_append.mp m with ma | mt
    · obtain ⟨v, _, he⟩ := List.mem_map.mp ma
      cases he
      exact le_rfl
    · rcases List.mem_cons.mp mt with bad | mem
      · cases bad
      · exact I.tasks.2.2.1 _ _ mem
  constructor
  · exact I.tasks.children _ (fun _ e => e)
  · rw [active_children, active, List.cons_append]
    exact List.nodup_cons.mpr ⟨fun m => (I.seen x).mpr m h, I.unique⟩
  · intro v
    rw [active_children, active, List.cons_append, List.mem_cons]
    change f v ≠ none ↔ v = x ∨ v ∈ active (visit r x :: l) ++ s.order
    rw [← I.seen]
    by_cases e : v = x
    · simp [f, e]
    · simp [f, e]
  · intro v u he
    rcases split v u he with ⟨rfl, rfl⟩ | old
    · exact I.tasks.1
    · exact I.origin _ _ old
  · intro v u he w y m
    have le := later w y m
    rcases split v u he with ⟨_, rfl⟩ | old
    · exact le
    · exact (I.early _ _ old _ _ List.mem_cons_self).trans le
  · intro v
    rw [← eq]
    exact p.offer more (I.starts v)
  · intro v u he y edge
    rcases split v u he with ⟨rfl, rfl⟩ | old
    · exact .inr ⟨_, _, rfl, .inr ⟨_, List.mem_map.mpr ⟨y, edge, rfl⟩, le_rfl⟩⟩
    · rw [← eq]
      exact p.due more (I.edges _ _ old _ edge)

theorem Inv.tagged (I : Inv a roots [] s) (x : V n) : Settled roots s.tag x x := by
  rcases I.starts x with done | ⟨_, bad, _⟩
  · exact done
  · cases bad

theorem Inv.complete (I : Inv a roots [] s) : s.order.Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup I.unique.of_append_right (List.nodup_finRange n)).mpr
  intro v
  obtain ⟨_, eq, _⟩ := I.tagged v
  exact iff_of_true ((I.seen v).mp (by simp [eq])) (List.mem_finRange _)

theorem Inv.no_reserve (I : Inv a roots [] s) : reserve a s.tag = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨_, eq, _⟩ := I.tagged v
  simp [eq]

theorem Inv.earliest (I : Inv a roots [] s) (p : Path a x y) :
    Settled roots s.tag y x := by
  induction p with
  | root => exact I.tagged _
  | step _ e ih =>
    obtain ⟨u, eq, le⟩ := ih
    rcases I.edges _ _ eq _ e with ⟨r, hr, lt⟩ | ⟨p, t, bad, _⟩
    · exact ⟨_, hr, lt.trans le⟩
    · simp at bad

theorem pending (xs ys : List (Request n)) (u : V n) :
    u ∈ active (xs ++ finish u :: ys) := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons e _ ih =>
    cases e with
    | visit => exact ih
    | finish => exact List.mem_cons_of_mem _ ih

/-- When a path leaves the finished vertices, its first unfinished vertex
is active. -/
theorem Inv.boundary (I : Inv a roots l s) (m : x ∈ s.order) (p : Path a x y) :
    y ∈ s.order ∨ ∃ z ∈ active l, Path a x z ∧ Path a z y := by
  induction p with
  | root => exact .inl m
  | @step u v q edge ih =>
    rcases ih with black | ⟨z, hz, left, right⟩
    · have tagged := (I.seen u).mpr (List.mem_append_right _ black)
      obtain ⟨r, eq⟩ := Option.ne_none_iff_exists'.mp tagged
      rcases I.edges _ _ eq _ edge with ⟨_, ev, _⟩ | ⟨xs, ys, el, _⟩
      · have mem := (I.seen v).mp (by simp [ev])
        rcases List.mem_append.mp mem with hv | hv
        · exact .inr ⟨v, hv, q.step edge, .root⟩
        · exact .inl hv
      · have gray : u ∈ active l := by rw [el]; exact pending ..
        exact ((List.nodup_append.mp I.unique).2.2 _ gray _ black rfl).elim
    · exact .inr ⟨z, hz, left, right.step edge⟩

/-- If a descendant finishes later, a vertex in the same strongly connected
component also finishes later. The output uses reverse finish order. -/
def Back (a : Row n) (o : List (V n)) (x : V n) :=
  ∀ y, Path a x y → o.idxOf y < o.idxOf x →
    ∃ z, Path a x z ∧ Path a z x ∧ o.idxOf z < o.idxOf x

theorem Inv.back (I : Inv a roots (finish x :: l) s) {o pre : List (V n)}
    (perm : o.Perm (List.finRange n)) (fin : o = pre ++ x :: s.order) : Back a o x := by
  have nd := perm.symm.nodup (List.nodup_finRange n)
  rw [fin] at nd
  have sep := (List.nodup_append.mp nd).2.2
  have first : o.idxOf x = pre.length := by
    have hx : x ∉ pre := fun m => sep _ m _ List.mem_cons_self rfl
    rw [fin, List.idxOf_append_of_notMem hx, List.idxOf_cons_self, Nat.add_zero]
  intro y py lt
  have later : y ∉ x :: s.order := by
    intro h
    have hy : y ∉ pre := fun m => sep _ m _ h rfl
    rw [first, fin, List.idxOf_append_of_notMem hy] at lt
    omega
  obtain ⟨z, hz, xz, _⟩ := (I.leave.boundary List.mem_cons_self py).resolve_left later
  have mz := perm.mem_iff.mpr (List.mem_finRange z)
  rw [fin] at mz
  have inPre := (List.mem_append.mp mz).resolve_right (fun m =>
    (List.nodup_append.mp I.leave.unique).2.2 _ hz _ m rfl)
  refine ⟨z, xz, I.tasks.1 _ hz, ?_⟩
  rw [first, fin, List.idxOf_append_of_mem inPre]
  exact List.idxOf_lt_length_of_mem inPre

theorem run_spec {k : ℕ} (I : Inv a roots l s) (budget : l.length + reserve a s.tag = k) :
    let f := run a k l s
    f.cost = k ∧ Inv a roots [] f.value ∧
      ∃ pre, f.value.order = pre ++ s.order ∧ ∀ x ∈ pre, Back a f.value.order x := by
  induction k generalizing l s with
  | zero =>
    have empty : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    exact ⟨rfl, I, [], rfl, by simp⟩
  | succ k ih =>
    cases l with
    | nil =>
      rw [I.no_reserve, List.length_nil] at budget
      omega
    | cons e l =>
      rw [List.length_cons] at budget
      cases e with
      | finish v =>
        have b : l.length + reserve a s.tag = k := by omega
        obtain ⟨cost, done, pre, eq, back⟩ := ih I.leave b
        simp only [run, Measured.bind, cost, Nat.add_comm 1 k]
        refine ⟨trivial, done, pre ++ [v], ?_, ?_⟩
        · rw [List.append_assoc]
          exact eq
        intro x m
        rcases List.mem_append.mp m with inPre | hv
        · exact back x inPre
        · rw [List.mem_singleton.mp hv]
          exact I.back done.complete eq
      | visit u v =>
        by_cases tag : (s.tag v).isSome
        · have b : l.length + reserve a s.tag = k := by omega
          obtain ⟨cost, post⟩ := ih (I.stale tag) b
          simp only [run, Measured.bind, tag, ↓reduceIte, cost, Nat.add_comm 1 k]
          exact ⟨trivial, post⟩
        · have empty : s.tag v = none := by simpa using tag
          obtain ⟨cost, post⟩ := ih (I.fresh empty) (by
            have := spend a empty u
            simp only [List.length_append, List.length_map, List.length_cons]
            omega)
          simp only [run, Measured.bind, tag, Bool.false_eq_true, ↓reduceIte, cost, Nat.add_comm 1 k]
          exact ⟨trivial, post⟩

theorem finish_all (a : Row n) (h : roots.Perm (List.finRange n)) :
    let f := forest a roots
    f.cost = work a ∧ Inv a roots [] f.value ∧ ∀ x, Back a f.value.order x := by
  have b : (roots.map fun r => visit r r).length + reserve a (fun _ => none) = work a := by
    have eq : (List.finRange n).toFinset = Finset.univ := by ext; simp
    rw [work, ← List.sum_toFinset _ (List.nodup_finRange n), eq]
    simp [reserve, h.length_eq, Finset.sum_add_distrib]
    rw [two_mul, ← Nat.add_assoc]
  obtain ⟨cost, done, pre, fin, back⟩ := run_spec (initial a h) b
  refine ⟨cost, done, fun x => back _ ?_⟩
  have mem := done.complete.mem_iff.mpr (List.mem_finRange x)
  rw [fin] at mem
  simpa using mem

theorem same_tag (a : Row n) (h : roots.Perm (List.finRange n)) (p : Path a x y)
    (q : Path a y x) : (forest a roots).value.tag x = (forest a roots).value.tag y := by
  have I := (finish_all a h).2.1
  obtain ⟨r, er, _⟩ := I.tagged x
  obtain ⟨t, et, _⟩ := I.tagged y
  obtain ⟨u, eu, le⟩ := I.earliest ((I.origin _ _ er).append p)
  obtain ⟨v, ev, ge⟩ := I.earliest ((I.origin _ _ et).append q)
  have := Option.some.inj (eu.symm.trans et)
  subst u
  have := Option.some.inj (ev.symm.trans er)
  subst v
  have eq := (List.idxOf_inj (h.mem_iff.mpr (List.mem_finRange r))).mp (le_antisymm ge le)
  exact er.trans ((congrArg some eq).trans et.symm)

end Proof

open Proof

/-- For any permutation of the roots, every vertex receives the first root
that reaches it. Each root, adjacency entry and finish contributes a pop. -/
theorem forest_spec (a : Row n) (roots : List (V n)) (h : roots.Perm (List.finRange n)) :
    let z := forest a roots
    z.cost = work a ∧ z.value.order.Perm (List.finRange n) ∧
    ∀ v, ∃ r, z.value.tag v = some r ∧ Path a r v ∧
      ∀ w, Path a w v → roots.idxOf r ≤ roots.idxOf w := by
  obtain ⟨cost, I, _⟩ := finish_all a h
  refine ⟨cost, I.complete, ?_⟩
  intro v
  obtain ⟨r, eq, _⟩ := I.tagged v
  refine ⟨r, eq, I.origin _ _ eq, ?_⟩
  intro w p
  obtain ⟨u, eu, le⟩ := I.earliest p
  rw [Option.some.inj (eq.symm.trans eu)]
  exact le

/-- Reverse finish order solves topological sorting on acyclic inputs. -/
theorem topo_iff (a : Row n) : Topo a (order a) ↔ ¬ cycle a := by
  have h := finish_all a (List.Perm.refl (List.finRange n))
  have perm : (order a).Perm (List.finRange n) := h.2.1.complete
  refine ⟨Topo.acyclic, fun ac => ⟨perm, ?_⟩⟩
  intro x y e
  have p : Path a x y := .step .root e
  apply lt_of_not_ge
  intro le
  rcases le.eq_or_lt with eq | lt
  · have same := (List.idxOf_inj (perm.mem_iff.mpr (List.mem_finRange y))).mp eq
    subst y
    exact ac ((cycle_iff a).mpr ⟨x, x, e, .root⟩)
  · obtain ⟨z, xz, zx, lt⟩ := h.2.2 x y p lt
    have ne : x ≠ z := fun eq => lt.ne (congrArg (fun i => (order a).idxOf i) eq.symm)
    cases xz with
    | root => exact ne rfl
    | step p e => exact ac ((cycle_iff a).mpr ⟨_, _, e, zx.append p⟩)

/-- Reverse the arc relation, using one entry per distinct predecessor. -/
def transpose (a : Row n) := cache fun x => (List.finRange n).filter (fun y => (a y).contains x)
def kosaraju (a : Row n) :=
  (forest a (List.finRange n)).bind fun z =>
    (forest (transpose a) z.order).map State.tag

theorem transpose_path {a : Row n} {x y : V n} : Path (transpose a) x y ↔ Path a y x := by
  constructor
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih =>
      simp [transpose] at e
      exact (Path.step .root e).append ih
  · intro p
    induction p with
    | root => exact .root
    | step _ e ih =>
      exact (Path.step .root (by simpa [transpose] using e) : Path (transpose a) _ _).append ih

/-- The earliest vertex reachable from a given vertex in reverse finish
order lies in its strongly connected component. -/
theorem first_reachable {a : Row n} {x r : V n} (p : Path a x r)
    (low : ∀ y, Path a x y → (order a).idxOf r ≤ (order a).idxOf y) : Path a r x := by
  let s := Finset.univ.filter fun y => strong a x y
  have mem (y : V n) : y ∈ s ↔ Path a x y ∧ Path a y x := by simp [s, strong_iff]
  have ne : s.Nonempty := ⟨x, (mem x).mpr ⟨.root, .root⟩⟩
  obtain ⟨u, hu, first⟩ := Finset.exists_min_image s (fun y => (order a).idxOf y) ne
  obtain ⟨xu, ux⟩ := (mem u).mp hu
  have h := finish_all a (List.Perm.refl (List.finRange n))
  rcases (low _ xu).eq_or_lt with eq | lt
  · have m : r ∈ order a := h.2.1.complete.mem_iff.mpr (List.mem_finRange r)
    rw [(List.idxOf_inj m).mp eq]
    exact ux
  · obtain ⟨z, uz, zu, earlier⟩ := h.2.2 u r (ux.append p) lt
    exact (earlier.not_ge (first z ((mem z).mpr ⟨xu.append uz, zu.append ux⟩))).elim

/-- Kosaraju's passes tag exactly the strongly connected components.
The cost counts stack pops in the traversals and excludes transpose construction. -/
theorem kosaraju_spec (a : Row n) :
    let z := kosaraju a
    z.cost = work a + work (transpose a) ∧
    ∀ x y, z.value x = z.value y ↔ Path a x y ∧ Path a y x := by
  obtain ⟨time, perm, _⟩ := forest_spec a (List.finRange n) .rfl
  obtain ⟨cost, _, tag⟩ := forest_spec (transpose a) (order a) perm
  have root (v : V n) : ∃ u, (kosaraju a).value v = some u ∧ Path a v u ∧ Path a u v := by
    obtain ⟨u, eq, p, low⟩ := tag v
    have vu := transpose_path.mp p
    exact ⟨u, eq, vu, first_reachable vu (fun y h => low y (transpose_path.mpr h))⟩
  refine ⟨congrArg₂ (· + ·) time cost, ?_⟩
  intro x y
  constructor
  · intro eq
    obtain ⟨r, er, xr, rx⟩ := root x
    obtain ⟨u, eu, yu, uy⟩ := root y
    have := Option.some.inj (er.symm.trans (eq.trans eu))
    subst u
    exact ⟨xr.append uy, yu.append rx⟩
  · rintro ⟨xy, yx⟩
    exact same_tag (transpose a) perm (transpose_path.mpr yx) (transpose_path.mpr xy)

/-- A DFS forest labels connected components of a symmetric adjacency relation. -/
theorem components_spec (a : Row n) (h : ∀ x y, y ∈ a x → x ∈ a y) :
    let z := forest a (List.finRange n)
    ∀ x y, z.value.tag x = z.value.tag y ↔ Path a x y := by
  have symm {x y} (p : Path a x y) : Path a y x := by
    induction p with
    | root => exact .root
    | step _ e ih => exact (Path.step .root (h _ _ e)).append ih
  have I := (finish_all a (List.Perm.refl (List.finRange n))).2.1
  intro z x y
  constructor
  · intro eq
    obtain ⟨u, eu, _⟩ := I.tagged y
    exact (symm (I.origin _ _ (eq.trans eu))).append (I.origin _ _ eu)
  · intro p
    exact same_tag a .rfl p (symm p)

end AlgorithmAnalysis.Postorder
