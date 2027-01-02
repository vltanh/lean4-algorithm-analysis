module
public import AlgorithmAnalysis.Advanced.LatticeTriangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pick's formula for a lattice triangle

Subdivide a triangle of doubled area greater than one at a nonvertex
lattice point. A point on a side gives two triangles. An interior point
gives three. Count their lattice points by inclusion and exclusion.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lattice
open Taxicab
variable {a b c p x : Point}

theorem subdivide_side (hp : p ∈ segment a b) (h : 0 ≤ triangle a b x) :
    0 ≤ triangle a p x ∧ 0 ≤ triangle p b x := by
  have e := area_sum a b x p
  rw [collinear hp, ← rotate p b x, rotate x a p, zero_add] at e
  obtain ⟨m,r,hm,lo,hi,u,v⟩ := hp
  have eq : m*triangle a p x = r*triangle a b x := by
    rw [triangle, mul_sub, ← mul_assoc, ← mul_assoc m, u,v]
    unfold triangle
    ring
  have small := mul_le_mul_of_nonneg_right hi h
  have pos := mul_nonneg lo h
  constructor <;> apply le_of_mul_le_mul_left _ hm <;> nlinarith

structure OnSide (a b c p : Point) : Prop where
  left : 0 < triangle a p c
  right : 0 < triangle p b c
  cover : closed a p c ∪ closed p b c = closed a b c
  meeting : closed a p c ∩ closed p b c = segment p c

theorem split_side (h : 0 < triangle a b c) (e : Extra a b c p)
    (on : p ∈ segment a b) : OnSide a b c p := by
  have zero := collinear on
  have left : 0 < triangle a p c := by
    rw [← rotate c a p]
    exact lt_of_le_of_ne e.inside.2.2 fun eq => e.left (vertex h zero eq.symm)
  have right : 0 < triangle p b c := by
    rw [rotate]
    exact lt_of_le_of_ne e.inside.2.1 fun eq => e.middle (vertex (rotated h) eq.symm zero)
  obtain ⟨va,vb,vc⟩ := vertices h
  refine ⟨left,right,?_,?_⟩
  · apply Set.Subset.antisymm
    · exact Set.union_subset (subtriangle left va e.inside vc) (subtriangle right e.inside vb vc)
    · rintro x ⟨u,v,w⟩
      obtain ⟨l,r⟩ := subdivide_side on u
      rcases le_total 0 (triangle p c x) with s | s
      · exact Or.inl ⟨l,s,w⟩
      · exact Or.inr ⟨r,v,by rw [turn]; omega⟩
  · rw [cycle a p c, cycle p b c, cycle b c p]
    ext x
    constructor
    · rintro ⟨l,r⟩
      apply (edge (rotated left)).mp
      exact ⟨l,le_antisymm (by have := r.1; rw [turn] at this; omega) l.1⟩
    · intro hx
      exact ⟨edge_subset (rotated left) hx,edge_subset (rotated (rotated right)) (reverse_mem hx)⟩

theorem adjacent (l : 0 < triangle a b p) (r : 0 < triangle b c p) :
    closed a b p ∩ closed b c p = segment b p := by
  rw [cycle a b p, cycle b c p, cycle c p b]
  ext x
  constructor
  · rintro ⟨u,v⟩
    apply (edge (rotated l)).mp
    exact ⟨u,le_antisymm (by have := v.1; rw [turn] at this; omega) u.1⟩
  · intro h
    exact ⟨edge_subset (rotated l) h,edge_subset (rotated (rotated r)) (reverse_mem h)⟩

theorem common (l : 0 < triangle a b p) (r : 0 < triangle b c p)
    (s : 0 < triangle c a p) :
    (closed a b p ∩ closed c a p) ∩ (closed b c p ∩ closed c a p) = {p} := by
  rw [Set.inter_comm (closed a b p), adjacent s l, adjacent r s]
  ext x
  constructor
  · rintro ⟨u,v⟩
    exact vertex (rotated (rotated s)) (collinear (reverse_mem v)) (collinear u)
  · rintro rfl
    exact ⟨end_mem _ _,end_mem _ _⟩

theorem fan_cover (h : 0 < triangle a b c) (l : 0 < triangle a b p)
    (r : 0 < triangle b c p) (s : 0 < triangle c a p) :
    (closed a b p ∪ closed b c p) ∪ closed c a p = closed a b c := by
  have hp : p ∈ closed a b c := ⟨l.le,r.le,s.le⟩
  obtain ⟨va,vb,vc⟩ := vertices h
  apply Set.Subset.antisymm
  · exact Set.union_subset (Set.union_subset (subtriangle l va vb hp)
      (subtriangle r vb vc hp)) (subtriangle s vc va hp)
  · rintro x ⟨u,v,w⟩
    have identity := normal a b c p x
    have ab (i : triangle a p x ≤ 0) (j : 0 ≤ triangle b p x) :
        x ∈ closed a b p := ⟨u,j,by rw [turn]; omega⟩
    have bc (i : triangle b p x ≤ 0) (j : 0 ≤ triangle c p x) :
        x ∈ closed b c p := ⟨v,j,by rw [turn]; omega⟩
    have ca (i : triangle c p x ≤ 0) (j : 0 ≤ triangle a p x) :
        x ∈ closed c a p := ⟨w,j,by rw [turn]; omega⟩
    by_cases m : triangle a p x ≤ 0
    · rcases le_or_gt 0 (triangle b p x) with n | n
      · exact Or.inl (Or.inl (ab m n))
      rcases le_or_gt 0 (triangle c p x) with t | t
      · exact Or.inl (Or.inr (bc n.le t))
      have := mul_nonpos_of_nonneg_of_nonpos r.le m
      have := mul_neg_of_pos_of_neg s n
      have := mul_neg_of_pos_of_neg l t
      omega
    · have ma : 0 < triangle a p x := by omega
      rcases le_or_gt (triangle c p x) 0 with t | t
      · exact Or.inr (ca t ma.le)
      rcases le_or_gt (triangle b p x) 0 with n | n
      · exact Or.inl (Or.inr (bc n t.le))
      have := mul_pos r ma
      have := mul_pos s n
      have := mul_pos l t
      omega

/-- Counting the closed triangle includes the vertices on every side. -/
structure Count (a b c : Point) : Prop where
  finite : (closed a b c).Finite
  formula : 2*((closed a b c).ncard : ℤ) =
    triangle a b c + steps a b + steps b c + steps c a + 2

theorem Count.rotate (h : Count a b c) : Count b c a := by
  constructor
  · rw [← cycle]; exact h.finite
  · rw [← cycle, ← Lattice.rotate, h.formula]
    ring

theorem unit_count (h : triangle a b c = 1) : Count a b c := by
  have next : triangle b c a = 1 := (rotate a b c).symm.trans h
  have last : triangle c a b = 1 := (rotate b c a).symm.trans next
  have pos : 0 < triangle a b c := by omega
  have ne : a ∉ ({b,c} : Set Point) := by
    simp [distinct pos, (distinct (rotated (rotated pos))).symm]
  constructor
  · rw [unit_closed h]
    exact ((Set.finite_singleton c).insert b).insert a
  · rw [unit_closed h, Set.ncard_insert_of_notMem ne, Set.ncard_pair (distinct (rotated pos)),
      unit_side h, unit_side next, unit_side last, h]
    rfl

theorem count_side (e : OnSide a b c p) (on : p ∈ segment a b)
    (l : Count a p c) (r : Count p b c) : Count a b c := by
  have card := Set.ncard_union_add_ncard_inter _ _ l.finite r.finite
  rw [e.cover, e.meeting, segment_count] at card
  have area := area_sum a b c p
  rw [collinear on, ← rotate p b c, rotate c a p] at area
  refine ⟨e.cover ▸ l.finite.union r.finite, ?_⟩
  have f := l.formula
  have g := r.formula
  rw [steps_symm c p] at g
  have := split_steps on
  omega

theorem count_fan (h : 0 < triangle a b c) (ha : 0 < triangle a b p)
    (hb : 0 < triangle b c p) (hc : 0 < triangle c a p)
    (l : Count a b p) (m : Count b c p) (r : Count c a p) : Count a b c := by
  have cover := fan_cover h ha hb hc
  have card := Set.ncard_union_add_ncard_inter _ _ (l.finite.union m.finite) r.finite
  rw [cover, Set.union_inter_distrib_right] at card
  have one := Set.ncard_union_add_ncard_inter _ _ l.finite m.finite
  rw [adjacent ha hb, segment_count] at one
  have two := Set.ncard_union_add_ncard_inter _ _ (l.finite.inter_of_left (closed c a p))
    (m.finite.inter_of_left (closed c a p))
  rw [common ha hb hc, Set.ncard_singleton] at two
  have eq : closed a b p ∩ closed c a p = segment a p :=
    (Set.inter_comm _ _).trans (adjacent hc ha)
  rw [eq, adjacent hb hc, segment_count, segment_count] at two
  rw [eq, adjacent hb hc] at card
  refine ⟨cover ▸ (l.finite.union m.finite).union r.finite,?_⟩
  have f := l.formula
  have g := m.formula
  have j := r.formula
  rw [steps_symm p a] at f
  rw [steps_symm p b] at g
  rw [steps_symm p c] at j
  have := area_sum a b c p
  omega

theorem side_step (h : 0 < triangle a b c) (e : Extra a b c p)
    (on : triangle a b p = 0)
    (ih : ∀ u v w, 0 < triangle u v w → triangle u v w < triangle a b c → Count u v w) :
    Count a b c := by
  have mem := (edge h).mp ⟨e.inside,on⟩
  have facts := split_side h e mem
  have area := area_sum a b c p
  rw [on, ← rotate p b c, rotate c a p] at area
  have l := facts.left
  have r := facts.right
  exact count_side facts mem (ih _ _ _ l (by omega)) (ih _ _ _ r (by omega))

theorem triangle_count (h : 0 < triangle a b c) : Count a b c := by
  induction size : (triangle a b c).toNat using Nat.strong_induction_on generalizing a b c with
  | ind n ih =>
    by_cases unit : triangle a b c = 1
    · exact unit_count unit
    have smaller (u v w) (pos : 0 < triangle u v w) (lt : triangle u v w < triangle a b c) :
        Count u v w := ih _ (by omega) pos rfl
    obtain ⟨p,e⟩ := extra_point (show 1 < triangle a b c by omega)
    obtain ⟨u,v,w⟩ := e.inside
    rcases u.eq_or_lt with hz | hu
    · exact side_step h e hz.symm smaller
    rcases v.eq_or_lt with hz | hv
    · have f := side_step (rotated h) e.rotate hz.symm
        (by rw [← rotate]; exact smaller)
      exact f.rotate.rotate
    rcases w.eq_or_lt with hz | hw
    · have f := side_step (rotated (rotated h)) e.rotate.rotate hz.symm
        (by rw [rotate c a b]; exact smaller)
      exact f.rotate
    have := area_sum a b c p
    exact count_fan h hu hv hw (smaller _ _ _ hu (by omega)) (smaller _ _ _ hv (by omega))
      (smaller _ _ _ hw (by omega))

end AlgorithmAnalysis.Lattice
