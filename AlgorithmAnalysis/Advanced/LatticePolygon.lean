module
public import AlgorithmAnalysis.Advanced.TrianglePick
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Lattice polygons assembled along diagonals

A triangulation records the directed boundary edges and the closed
lattice region. Gluing cancels oppositely directed copies of a diagonal.
The pieces may meet only on that diagonal. The half-open boundary edges
then partition the boundary lattice points.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lattice
open Taxicab
abbrev Edge := Point × Point

def boundary (es : List Edge) : Set Point :=
  {p | ∃ e ∈ es, p ∈ segment e.1 e.2}

def arc (e : Edge) := halfOpen e.1 e.2
def signed (es : List Edge) : ℤ := (es.map fun e => det e.1 e.2).sum
def perimeter (es : List Edge) : ℕ := (es.map fun e => steps e.1 e.2).sum

inductive Triangulates : List Edge → Set Point → Prop
  | base {a b c : Point} (pos : 0 < triangle a b c) :
    Triangulates [(a,b),(b,c),(c,a)] (closed a b c)
  | glue {a b : Point} {l r : List Edge} {P Q : Set Point}
      (left : Triangulates ((a,b)::l) P) (right : Triangulates ((b,a)::r) Q)
      (meet : P ∩ Q ⊆ segment a b) : Triangulates (l++r) (P ∪ Q)
  | perm {es fs : List Edge} {P : Set Point} (t : Triangulates es P) (p : es.Perm fs) :
    Triangulates fs P

variable {es fs l r : List Edge} {P Q : Set Point} {a b c p : Point}

theorem arc_disjoint (h : 0 < triangle a b c) : Disjoint (arc (a,b)) (arc (b,c)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨m,ne⟩ ⟨n,_⟩
  exact ne (vertex (rotated h) (collinear n) (collinear m))

def Simple (es : List Edge) := es.Pairwise fun e f => Disjoint (arc e) (arc f)

namespace Triangulates

theorem nondegenerate (t : Triangulates es P) : ∀ e ∈ es, e.1 ≠ e.2 := by
  induction t with
  | base pos => simp [distinct pos, distinct (rotated pos), distinct (rotated (rotated pos))]
  | glue _ _ _ il ir =>
    simp only [List.forall_mem_cons] at il ir
    exact List.forall_mem_append.mpr ⟨il.2,ir.2⟩
  | perm _ p ih => exact fun e he => ih e (p.mem_iff.mpr he)

theorem contains (t : Triangulates es P) : ∀ e ∈ es, segment e.1 e.2 ⊆ P := by
  induction t with
  | @base a b c pos =>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨edge_subset pos, ?_, ?_⟩
    · rw [cycle]; exact edge_subset (rotated pos)
    · rw [cycle, cycle b c a]; exact edge_subset (rotated (rotated pos))
  | glue _ _ _ il ir =>
    simp only [List.forall_mem_cons] at il ir
    exact List.forall_mem_append.mpr
      ⟨fun e he p hp => Or.inl (il.2 e he hp), fun e he p hp => Or.inr (ir.2 e he hp)⟩
  | perm _ perm ih => exact fun e he => ih e (perm.mem_iff.mpr he)

theorem boundary_subset (t : Triangulates es P) : boundary es ⊆ P := by
  rintro p ⟨e,he,hp⟩
  exact t.contains e he hp

theorem intersection (u : Triangulates ((a,b)::l) P) (v : Triangulates ((b,a)::r) Q)
    (meet : P ∩ Q ⊆ segment a b) : P ∩ Q = segment a b := by
  apply Set.Subset.antisymm meet
  intro x hx
  exact ⟨u.contains _ List.mem_cons_self hx, v.contains _ List.mem_cons_self (reverse_mem hx)⟩

theorem simple (t : Triangulates es P) : Simple es := by
  induction t with
  | base pos =>
    simp [Simple, arc_disjoint pos, arc_disjoint (rotated pos),
      (arc_disjoint (rotated (rotated pos))).symm]
  | @glue a b l r P Q u v meet il ir =>
    rw [Simple, List.pairwise_cons] at il ir
    refine List.pairwise_append.mpr ⟨il.2,ir.2,?_⟩
    intro e he f hf
    apply Set.disjoint_left.mpr
    intro x ex fx
    have diag : x ∈ segment a b :=
      meet ⟨u.contains e (List.mem_cons_of_mem _ he) ex.1,
        v.contains f (List.mem_cons_of_mem _ hf) fx.1⟩
    have ne := u.nondegenerate _ List.mem_cons_self
    by_cases eq : x = b
    · exact Set.disjoint_left.mp (ir.1 _ hf)
        ⟨reverse_mem diag, fun h => ne (h.symm.trans eq)⟩ fx
    · exact Set.disjoint_left.mp (il.1 _ he) ⟨diag,eq⟩ ex
  | perm _ p ih => exact p.pairwise ih (fun h => h.symm)

def Linked (es : List Edge) : Prop := ∀ e ∈ es, ∃ f ∈ es, f.1 = e.2

theorem successor {a b : Point} (ne : a ≠ b) (h : Linked ((a,b)::l)) :
    ∃ f ∈ l, f.1 = b := by
  obtain ⟨f,m,e⟩ := h _ List.mem_cons_self
  rcases List.mem_cons.mp m with rfl | m
  · exact (ne e).elim
  · exact ⟨f,m,e⟩

theorem link (ne : a ≠ b) (u : Linked ((a,b)::l)) (v : Linked ((b,a)::r))
    (e : Edge) (he : e ∈ l) : ∃ f ∈ l++r, f.1 = e.2 := by
  obtain ⟨f,hf,eq⟩ := u e (List.mem_cons_of_mem _ he)
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨g,hg,eg⟩ := successor ne.symm v
    exact ⟨g, List.mem_append_right _ hg, eg.trans eq⟩
  · exact ⟨f,List.mem_append_left _ hf,eq⟩

theorem linked (t : Triangulates es P) : Linked es := by
  induction t with
  | base pos => simp [Linked]
  | glue u v _ il ir =>
    have ne := u.nondegenerate _ List.mem_cons_self
    intro e he
    rcases List.mem_append.mp he with hl|hr
    · exact link ne il ir e hl
    · obtain ⟨f,hf,eq⟩ := link (Ne.symm ne) ir il e hr
      exact ⟨f,List.perm_append_comm.mem_iff.mp hf,eq⟩
  | perm _ p ih =>
    intro e he
    obtain ⟨f,hf,eq⟩ := ih e (p.mem_iff.mpr he)
    exact ⟨f,p.mem_iff.mp hf,eq⟩

end Triangulates

def arcs (es : List Edge) : Set Point := {p | ∃ e ∈ es, p ∈ arc e}

theorem arcs_count (s : Simple es) : (arcs es).Finite ∧ (arcs es).ncard = perimeter es := by
  induction es with
  | nil =>
    have eq : arcs [] = ∅ := by ext; simp [arcs]
    rw [eq,Set.ncard_empty]
    exact ⟨Set.finite_empty,rfl⟩
  | cons e es ih =>
    obtain ⟨sep,rest⟩ := List.pairwise_cons.mp s
    obtain ⟨finite,count⟩ := ih rest
    have a : (arc e).Finite := (segment_finite _ _).sdiff
    have eq : arcs (e::es) = arc e ∪ arcs es := by ext; simp [arcs]
    have disjoint : Disjoint (arc e) (arcs es) := by
      apply Set.disjoint_left.mpr
      rintro p hp ⟨f,hf,hp'⟩
      exact Set.disjoint_left.mp (sep _ hf) hp hp'
    rw [eq,Set.ncard_union_eq disjoint a finite, count, arc, halfOpen_count]
    exact ⟨a.union finite, by simp [perimeter]⟩

theorem Triangulates.boundary_arcs (t : Triangulates es P) : boundary es = arcs es := by
  ext p
  constructor
  · rintro ⟨e,he,hp⟩
    by_cases eq : p = e.2
    · obtain ⟨f,hf,eq'⟩ := t.linked e he
      rw [eq,← eq']
      exact ⟨f,hf,start_mem _ _,t.nondegenerate f hf⟩
    · exact ⟨e,he,hp,eq⟩
  · rintro ⟨e,he,hp,_⟩
    exact ⟨e,he,hp⟩

theorem boundary_count (t : Triangulates es P) : (boundary es).ncard = perimeter es :=
  t.boundary_arcs ▸ (arcs_count t.simple).2

theorem glue_signed (a b : Point) (l r : List Edge) :
    signed (l++r) = signed ((a,b)::l) + signed ((b,a)::r) := by
  simp only [signed, List.map_append, List.sum_append, List.map_cons, List.sum_cons, det]
  ring

theorem glue_perimeter (a b : Point) (l r : List Edge) :
    perimeter ((a,b)::l) + perimeter ((b,a)::r) = perimeter (l++r) + 2*steps a b := by
  simp only [perimeter, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    steps_symm b a]
  omega

structure Region (es : List Edge) (P : Set Point) : Prop where
  finite : P.Finite
  positive : 0 < signed es
  count : 2*(P.ncard : ℤ) = signed es + perimeter es + 2

theorem region (t : Triangulates es P) : Region es P := by
  induction t with
  | @base a b c pos =>
    have ct := triangle_count pos
    have side : signed [(a,b),(b,c),(c,a)] = triangle a b c := by
      rw [area_edges]
      simp [signed, add_assoc]
    refine ⟨ct.finite, by rw [side]; exact pos, ?_⟩
    rw [side,ct.formula]
    simp [perimeter,add_assoc]
  | @glue a b l r P Q u v meet il ir =>
    have card := Set.ncard_union_add_ncard_inter _ _ il.finite ir.finite
    rw [u.intersection v meet, segment_count] at card
    have per := glue_perimeter a b l r
    have left := il.count
    have right := ir.count
    refine ⟨il.finite.union ir.finite,?_,?_⟩
    · rw [glue_signed a b]
      exact add_pos il.positive ir.positive
    · rw [glue_signed a b]
      omega
  | @perm es fs _ _ p ih =>
    have sign := (p.map fun e => det e.1 e.2).sum_eq
    have base := (p.map fun e => steps e.1 e.2).sum_eq
    change signed es = signed fs at sign
    change perimeter es = perimeter fs at base
    exact ⟨ih.finite, by rw [← sign]; exact ih.positive,
      by rw [← sign, ← base]; exact ih.count⟩

def interior (es : List Edge) (P : Set Point) := P \ boundary es

theorem pick (t : Triangulates es P) :
    signed es = 2*((interior es P).ncard : ℤ) + (boundary es).ncard - 2 := by
  have h := region t
  have sub := t.boundary_subset
  have card := Set.ncard_sdiff_add_ncard P (boundary es) h.finite (h.finite.subset sub)
  rw [Set.union_eq_self_of_subset_right sub] at card
  have := h.count
  have := boundary_count t
  unfold interior
  omega

/-- Either orientation of the boundary is allowed. -/
def Polygon (es : List Edge) (P : Set Point) : Prop :=
  Triangulates es P ∨ Triangulates (es.map Prod.swap) P

theorem reverse_boundary (es : List Edge) : boundary (es.map Prod.swap) = boundary es := by
  ext p
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp m
    exact ⟨f,mf,reverse_mem h⟩
  · rintro ⟨e,m,h⟩
    exact ⟨_,List.mem_map_of_mem m,reverse_mem h⟩

theorem reverse_signed (es : List Edge) : signed (es.map Prod.swap) = -signed es := by
  induction es with
  | nil => simp [signed]
  | cons e es ih =>
    simp only [signed, List.map_cons, List.sum_cons, Prod.fst_swap, Prod.snd_swap] at ih ⊢
    rw [ih]
    unfold det
    ring

theorem reverse_perimeter (es : List Edge) : perimeter (es.map Prod.swap) = perimeter es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [perimeter,List.map_cons,List.sum_cons,Prod.fst_swap,Prod.snd_swap] at ih ⊢
    rw [ih,steps_symm e.2 e.1]

theorem pick_abs (t : Polygon es P) :
    |signed es| = 2*((interior es P).ncard : ℤ) + (boundary es).ncard - 2 ∧
    perimeter es = (boundary es).ncard := by
  rcases t with t|t
  · exact ⟨(abs_of_pos (region t).positive).trans (pick t), (boundary_count t).symm⟩
  · have h := pick t
    have b := boundary_count t
    have pos := (region t).positive
    rw [reverse_signed] at pos
    rw [reverse_signed, interior, reverse_boundary] at h
    rw [reverse_perimeter,reverse_boundary] at b
    exact ⟨(abs_of_neg (by omega : signed es < 0)).trans h,b.symm⟩

end AlgorithmAnalysis.Lattice
