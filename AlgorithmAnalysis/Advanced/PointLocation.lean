module
public import AlgorithmAnalysis.Advanced.HorizontalRay

/-!
# Point location in a lattice polygon

An internal diagonal occurs twice in the triangulation and cancels
from ray parity. For a point on the diagonal, the incident regions
have complementary tie rules. The query needs only the boundary.
-/

@[expose] public section
namespace AlgorithmAnalysis.PointLocation
open AlgorithmAnalysis.Lattice Taxicab HorizontalRay
variable {a b c p : Point} {es fs l r : List Edge} {P Q : Set Point}

def Away (p : Point) (es : List Edge) : Prop := ∀ e ∈ es, p ≠ e.1

structure Correct (p : Point) (es : List Edge) (P : Set Point) : Prop where
  off : p ∉ boundary es → (ray p es = true ↔ p ∈ P)
  on : ∀ e ∈ es, p ∈ segment e.1 e.2 → (ray p es = true ↔ tie e.1 e.2)

theorem side (h : 0 < triangle a b c) (pa : p ≠ a) (pb : p ≠ b)
    (x : p ∈ segment a b) :
    (Left a b p ∧ Left b c p ∧ Left c a p) ↔ tie a b := by
  obtain ⟨m,e⟩ := (edge h).mpr x
  have bpos := lt_of_le_of_ne m.2.1 fun eq => pb (vertex (rotated h) eq.symm e)
  have cpos := lt_of_le_of_ne m.2.2 fun eq => pa (vertex h e eq.symm)
  simp [Left,e,bpos,cpos]

theorem base (h : 0 < triangle a b c) (away : Away p [(a,b),(b,c),(c,a)]) :
    Correct p [(a,b),(b,c),(c,a)] (closed a b c) := by
  simp [Away] at away
  obtain ⟨pa,pb,pc⟩ := away
  have test := triangle_test h pa pb pc
  unfold HorizontalRay.Test at test
  constructor
  · intro off
    rw [test]
    constructor
    · rintro ⟨u,v,w⟩
      exact ⟨u.nonneg,v.nonneg,w.nonneg⟩
    · intro m
      have zero (e : Edge) (he : e ∈ [(a,b),(b,c),(c,a)]) : p ∉ segment e.1 e.2 :=
        fun hp => off ⟨e,he,hp⟩
      refine ⟨.inl (lt_of_le_of_ne m.1 ?_),.inl (lt_of_le_of_ne m.2.1 ?_),
        .inl (lt_of_le_of_ne m.2.2 ?_)⟩
      · exact fun eq => zero (a,b) (by simp) ((edge h).mp ⟨m,eq.symm⟩)
      · rw [cycle] at m
        exact fun eq => zero (b,c) (by simp) ((edge (rotated h)).mp ⟨m,eq.symm⟩)
      · rw [← cycle c a b] at m
        exact fun eq => zero (c,a) (by simp) ((edge (rotated (rotated h))).mp ⟨m,eq.symm⟩)
  · intro e he x
    rw [test]
    simp only [List.mem_cons,List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    · exact side h pa pb x
    · have := side (rotated h) pb pc x
      dsimp
      rw [← this, and_comm, and_assoc]
    · have := side (rotated (rotated h)) pc pa x
      dsimp
      rw [← this, ← and_assoc, and_comm]

theorem boundary_perm (h : es.Perm fs) : boundary es = boundary fs := by
  ext p
  simp only [boundary, Set.mem_ofPred_eq, h.mem_iff]

theorem proper (t : Triangulates es P) (away : Away p es)
    {e : Edge} (m : e ∈ es) : p ≠ e.2 := by
  obtain ⟨f,hf,eq⟩ := t.linked e m
  exact eq ▸ away f hf

theorem diagonal (t : Triangulates ((a,b)::es) P) (away : Away p ((a,b)::es))
    (h : p ∈ segment a b) : p ∉ boundary es := by
  rintro ⟨e,m,xe⟩
  have sep := (List.pairwise_cons.mp t.simple).1 e m
  exact Set.disjoint_left.mp sep ⟨h,proper t away List.mem_cons_self⟩
    ⟨xe,proper t away (List.mem_cons_of_mem _ m)⟩

theorem exterior (t : Triangulates es P) (h : Correct p es P) (out : p ∉ P) :
    ray p es = false := by
  have no : p ∉ boundary es := fun u => out (t.boundary_subset u)
  exact Bool.eq_false_iff.mpr fun eq => out ((h.off no).mp eq)

theorem join (u : Triangulates ((a,b)::l) P) (v : Triangulates ((b,a)::r) Q)
    (meet : P ∩ Q ⊆ segment a b)
    (iu : Away p ((a,b)::l) → Correct p ((a,b)::l) P)
    (iv : Away p ((b,a)::r) → Correct p ((b,a)::r) Q)
    (away : Away p (l++r)) : Correct p (l++r) (P∪Q) := by
  have ne : a ≠ b := u.nondegenerate _ List.mem_cons_self
  obtain ⟨ea,ma,sa⟩ := Triangulates.successor ne.symm v.linked
  obtain ⟨eb,mb,sb⟩ := Triangulates.successor ne u.linked
  have pa : p ≠ a := sa ▸ away ea (List.mem_append_right l ma)
  have pb : p ≠ b := sb ▸ away eb (List.mem_append_left r mb)
  have al : Away p ((a,b)::l) :=
    List.forall_mem_cons.mpr ⟨pa,fun e he => away e (List.mem_append_left r he)⟩
  have ar : Away p ((b,a)::r) :=
    List.forall_mem_cons.mpr ⟨pb,fun e he => away e (List.mem_append_right l he)⟩
  have left := iu al
  have right := iv ar
  by_cases diag : p ∈ segment a b
  · have no : p ∉ boundary (l++r) := by
      rintro ⟨e,h,x⟩
      rcases List.mem_append.mp h with m|m
      · exact diagonal u al diag ⟨e,m,x⟩
      · exact diagonal v ar (reverse_mem diag) ⟨e,m,x⟩
    have yes : ray p (l++r) = true := by
      have le : ray p ((a,b)::l) = true ↔ tie a b := left.on _ List.mem_cons_self diag
      have ri : ray p ((b,a)::r) = true ↔ tie b a :=
        right.on _ List.mem_cons_self (reverse_mem diag)
      rw [flip ne] at le
      rw [cancel_diagonal a b]
      by_cases e : tie b a
      · rw [ri.mpr e, Bool.eq_false_iff.mpr (fun x => le.mp x e)]
        rfl
      · rw [le.mpr e, Bool.eq_false_iff.mpr (fun x => e (ri.mp x))]
        rfl
    exact ⟨fun _ => iff_of_true yes (.inl (u.contains _ List.mem_cons_self diag)),
      fun e m x => (no ⟨e,m,x⟩).elim⟩
  constructor
  · intro off
    have noL : p ∉ boundary ((a,b)::l) := by
      rintro ⟨e,m,x⟩
      rcases List.mem_cons.mp m with rfl|me
      · exact diag x
      · exact off ⟨_, List.mem_append_left _ me,x⟩
    have noR : p ∉ boundary ((b,a)::r) := by
      rintro ⟨e,m,x⟩
      rcases List.mem_cons.mp m with rfl|me
      · exact diag (reverse_mem x)
      · exact off ⟨_, List.mem_append_right _ me,x⟩
    rw [cancel_diagonal a b]
    by_cases m : p ∈ P
    · have n : p ∉ Q := fun x => diag (meet ⟨m,x⟩)
      rw [(left.off noL).mpr m, exterior v right n]
      exact iff_of_true rfl (.inl m)
    · rw [exterior u left m, Bool.false_xor, right.off noR]
      simp [m]
  · intro e m x
    rw [cancel_diagonal a b]
    rcases List.mem_append.mp m with ml|mr
    · have has := u.contains e (List.mem_cons_of_mem _ ml) x
      have out : p ∉ Q := fun d => diag (meet ⟨has,d⟩)
      rw [exterior v right out, Bool.xor_false]
      exact left.on e (List.mem_cons_of_mem _ ml) x
    · have has := v.contains e (List.mem_cons_of_mem _ mr) x
      have out : p ∉ P := fun d => diag (meet ⟨d,has⟩)
      rw [exterior u left out, Bool.false_xor]
      exact right.on e (List.mem_cons_of_mem _ mr) x

theorem correct (t : Triangulates es P) (away : Away p es) : Correct p es P := by
  induction t with
  | base h => exact base h away
  | glue u v meet iu iv => exact join u v meet iu iv away
  | perm _ perm ih =>
    have h := ih (fun e he => away e (perm.mem_iff.mp he))
    constructor
    · rw [← ray_perm perm, ← boundary_perm perm]
      exact h.off
    · rw [← ray_perm perm]
      exact fun e m x => h.on e (perm.mem_iff.mpr m) x

theorem reverse_ray (p : Point) (es : List Edge) : ray p (es.map Prod.swap) = ray p es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons, Prod.swap_prod_mk, ray_cons, ih, reverse_crosses a b p]

theorem off_edge (t : Triangulates es P) (off : p ∉ boundary es) :
    ray p es = true ↔ p ∈ P := by
  have away : Away p es := by
    rintro e he eq
    exact off ⟨e,he,eq.symm ▸ start_mem _ _⟩
  exact (correct t away).off off

theorem parity_iff (t : Lattice.Polygon es P) (off : p ∉ boundary es) :
    ray p es = true ↔ p ∈ P := by
  rcases t with t | t
  · exact off_edge t off
  · rw [← reverse_ray]
    exact off_edge t (by rwa [reverse_boundary])

inductive Visit | edge
inductive Position | outside | inside | boundary
  deriving Repr, DecidableEq

def inspect (p : Point) (e : Edge) : Bool × Bool :=
  (decide (OnEdge e.1 e.2 p), crosses p e)

/-- Keep boundary incidence and crossing parity separate until the end. -/
def scan (p : Point) : List Edge → Measured Visit (Bool × Bool)
  | [] => .pure (false,false)
  | e::es => (Measured.tick Visit (inspect p e)).bind fun h =>
      (scan p es).map fun v => (h.1 || v.1, h.2 ^^ v.2)

theorem scan_spec (p : Point) (es : List Edge) :
    ((scan p es).value.1 = true ↔ p ∈ boundary es) ∧
    (scan p es).value.2 = ray p es ∧ (scan p es).cost = es.length := by
  induction es with
  | nil => simp [scan,Measured.pure,boundary,ray]
  | cons e es ih =>
    obtain ⟨on,pair,cost⟩ := ih
    simp only [scan, Measured.bind, Measured.map, Measured.tick, inspect,
      Bool.or_eq_true, decide_eq_true_eq, on, ← on_edge, pair, ray_cons, cost]
    simp [boundary, Nat.add_comm]

def locate (ps : List Point) (p : Point) :=
  (scan p (outline ps)).map fun z =>
    if z.1 then Position.boundary else if z.2 then Position.inside else Position.outside

theorem locate_cost (ps : List Point) (p : Point) : (locate ps p).cost = ps.length :=
  (scan_spec p _).2.2.trans (outline_spec ps).2.2

theorem locate_spec {ps : List Point} (t : Lattice.Polygon (outline ps) P) (p : Point) :
    let z := (locate ps p).value
    (z = .boundary ↔ p ∈ boundary (outline ps)) ∧
    (z = .inside ↔ p ∈ interior (outline ps) P) ∧
    (z = .outside ↔ p ∉ P) := by
  have subset : boundary (outline ps) ⊆ P := by
    rcases t with tri|tri
    · exact tri.boundary_subset
    · rw [← reverse_boundary]; exact tri.boundary_subset
  obtain ⟨on,pair,_⟩ := scan_spec p (outline ps)
  simp only [locate, Measured.map,pair]
  by_cases h : p ∈ boundary (outline ps)
  · simp [on.mpr h, h, subset h, interior]
  · have off := Bool.eq_false_iff.mpr fun eq => h (on.mp eq)
    by_cases mem : p ∈ P
    · simp [off, (parity_iff t h).mpr mem, mem, interior, h]
    · have no := Bool.eq_false_iff.mpr fun eq => mem ((parity_iff t h).mp eq)
      simp [off,no,mem,interior,h]

end AlgorithmAnalysis.PointLocation
