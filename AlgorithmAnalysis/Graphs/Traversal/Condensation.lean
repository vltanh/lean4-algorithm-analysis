module
public import AlgorithmAnalysis.Graphs.Traversal.Postorder

/-!
# Components in topological order

Build adjacency lists in both directions. The second depth-first
forest chooses the earliest vertex reachable in reverse finish order.
Its tags are strongly connected component representatives, and each
crossing arc increases the representative's position in the order.
-/
@[expose] public section
namespace AlgorithmAnalysis.Condensation
open Measured Finset Bucket Search
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Edges (n : ℕ) := List (V n × V n)
abbrev Label (n : ℕ) := V n → V n
abbrev Weights (n : ℕ) := V n → ℕ
inductive Event | pop | arc | vertex

@[macro_inline] def put (g : Row n) (x y : V n) := Function.update g x (y::g x)

def make : Edges n → Measured Event (Row n)
  | [] => .pure fun _ => []
  | (x,y)::es => (make es).bind fun g => tick Event (put g x y)

def adj (es : Edges n) := (make es).value

theorem adj_iff (es : Edges n) (x y : V n) : y ∈ adj es x ↔ (x,y) ∈ es := by
  induction es with
  | nil => simp [adj,make,Measured.pure]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    change y ∈ put (adj es) u v x ↔ _
    by_cases h : x=u <;> simp [put,h,ih]; grind

theorem make_spec (es : Edges n) :
    (make es).cost = es.length ∧ ((List.finRange n).map (fun x => (adj es x).length)).sum =
      es.length := by
  induction es with
  | nil => simp [make,Measured.pure,adj]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    refine ⟨by simp [make,Measured.bind,tick,ih.1],?_⟩
    rw [List.length_cons,← ih.2,← List.sum_toFinset _ (List.nodup_finRange _),
      ← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,
      ← add_sum_erase _ _ (mem_univ u),← add_sum_erase _ (fun x =>
        (adj es x).length) (mem_univ u)]
    have eq (x) (m : x ∈ univ.erase u) : adj ((u,v)::es) x = adj es x := by
      change put (adj es) u v x = _
      simp [put,(mem_erase.mp m).1]
    rw [sum_congr rfl (fun x m => congrArg List.length (eq x m))]
    change (put (adj es) u v u).length + _ = _
    simp [put,Nat.add_assoc,Nat.add_comm]

theorem work (es : Edges n) : Postorder.work (adj es) = 2*n+es.length := by
  rw [Postorder.work,(make_spec es).2]

def rev (es : Edges n) := es.map Prod.swap

theorem reverse {es : Edges n} {x y : V n} (h : Path (adj es) x y) : Path (adj (rev es)) y x := by
  induction h with
  | root => exact .root
  | step _ e ih =>
    refine (Path.step .root ?_).append ih
    exact (adj_iff _ _ _).mpr (List.mem_map.mpr ⟨_,(adj_iff _ _ _).mp e,rfl⟩)

theorem reverse_iff (es : Edges n) (x y : V n) :
    Path (adj (rev es)) y x ↔ Path (adj es) x y := by
  refine ⟨fun h => ?_,reverse⟩
  have e : rev (rev es) = es := by simp [rev,Function.comp_def]
  simpa only [e] using reverse h

structure Partition (n : ℕ) where
  order : List (V n)
  root : Label n

def splitGraph (es : Edges n) :=
  (make es).bind fun a => (make (rev es)).bind fun b =>
  ((Postorder.forest a (List.finRange n)).reprice Event 1).bind fun z =>
  ((Postorder.forest b z.order).reprice Event 1).map fun u =>
    Partition.mk z.order (fun x => (u.tag x).getD x)

def pos (q : Partition n) (x : V n) := q.order.idxOf x

structure Correct (es : Edges n) (q : Partition n) : Prop where
  perm : q.order.Perm (List.finRange n)
  forward : ∀ x, Path (adj es) x (q.root x)
  back : ∀ x, Path (adj es) (q.root x) x
  first : ∀ x y, Path (adj es) x y → pos q (q.root x) ≤ pos q y

theorem splitGraph_spec (es : Edges n) :
    (splitGraph es).cost = 4*n+4*es.length ∧ Correct es (splitGraph es).value := by
  obtain ⟨a,p,_⟩ := Postorder.forest_spec (adj es) _ (List.Perm.refl (List.finRange n))
  obtain ⟨b,_,tag⟩ := Postorder.forest_spec (adj (rev es)) _ p
  rw [work] at a b
  have len : (rev es).length = es.length := List.length_map _
  have spec (v : V n) :
      let q := (splitGraph es).value
      Path (adj es) v (q.root v) ∧ Path (adj es) (q.root v) v ∧
        ∀ y, Path (adj es) v y → pos q (q.root v) ≤ pos q y := by
    obtain ⟨r,e,h,l⟩ := tag v
    have vr := (reverse_iff es _ _).mp h
    let roots := (Postorder.forest (adj es) (List.finRange n)).value.order
    have er : (splitGraph es).value.root v = r := by
      change (((Postorder.forest (adj (rev es)) roots).value.tag v).getD v) = r
      rw [e]; rfl
    dsimp only
    rw [er]
    have least (y) (t : Path (adj es) v y) := l y (reverse t)
    exact ⟨vr,Postorder.first_reachable vr least,least⟩
  refine ⟨?_,p,fun x => (spec x).1,fun x => (spec x).2.1,fun x => (spec x).2.2⟩
  simp only [splitGraph,Measured.bind,Measured.map,reprice,Nat.one_mul,(make_spec _).1,len]
  unfold adj at a b
  omega

variable {es : Edges n} {q : Partition n}

theorem Correct.monotone (c : Correct es q) {x y} (p : Path (adj es) x y) :
    pos q (q.root x) ≤ pos q (q.root y) := c.first x _ (p.append (c.forward _))

theorem Correct.same (c : Correct es q) (x y) :
    q.root x = q.root y ↔ Path (adj es) x y ∧ Path (adj es) y x := by
  constructor
  · intro e
    have xy := c.forward x
    have yx := c.back x
    rw [e] at xy yx
    exact ⟨xy.append (c.back _),(c.forward _).append yx⟩
  · rintro ⟨a,b⟩
    exact (List.idxOf_inj (c.perm.mem_iff.mpr (List.mem_finRange _))).mp
      (le_antisymm (c.monotone a) (c.monotone b))

theorem Correct.fixed (c : Correct es q) (x : V n) : q.root (q.root x) = q.root x :=
  (c.same _ _).mpr ⟨c.back x,c.forward x⟩

def project (q : Partition n) (es : Edges n) :=
  es.map fun (u,v) => (q.root u,q.root v)

theorem project_iff (q : Partition n) (es : Edges n) (x y : V n) :
    y ∈ adj (project q es) x ↔ ∃ u v, v ∈ adj es u ∧ q.root u = x ∧ q.root v = y := by
  simp [adj_iff,project]

theorem Correct.increases (c : Correct es q) (x y : V n)
    (e : y ∈ adj (project q es) x) (ne : y ≠ x) : pos q x < pos q y := by
  obtain ⟨u,v,m,rfl,rfl⟩ := (project_iff _ _ _ _).mp e
  apply lt_of_le_of_ne (c.monotone (.step .root m))
  exact fun h => ne ((List.idxOf_inj (c.perm.mem_iff.mpr (List.mem_finRange _))).mp h.symm)

def cell (q : Partition n) (v : V n) := univ.filter fun x => q.root x = v

def gather (q : Partition n) (w : Weights n) : List (V n) → Measured Event (Weights n)
  | [] => .pure fun _ => 0
  | x::xs => (gather q w xs).bind fun h =>
    tick Event (Function.update h (q.root x) (w x+h (q.root x)))

theorem gather_spec (q : Partition n) (w : Weights n) :
    (gather q w (List.finRange n)).cost = n ∧
    ∀ v, (gather q w (List.finRange n)).value v = ∑ x ∈ cell q v, w x := by
  have aux (xs : List (V n)) :
      (gather q w xs).cost = xs.length ∧ ∀ v,
      (gather q w xs).value v = (xs.map fun x => if q.root x=v then w x else 0).sum := by
    induction xs with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons x xs ih =>
      simp only [gather,Measured.bind,tick,ih.1,List.length_cons,List.map_cons,List.sum_cons]
      refine ⟨trivial,fun v => ?_⟩
      by_cases h : v=q.root x
      · subst v; simp [ih.2]
      · simp [h,Ne.symm h,ih.2]
  obtain ⟨c,m⟩ := aux (List.finRange n)
  refine ⟨by simpa using c,fun v => ?_⟩
  rw [m,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,cell,sum_filter]

end AlgorithmAnalysis.Condensation
