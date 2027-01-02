module
public import AlgorithmAnalysis.Advanced.LatticeSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subdivision of lattice triangles

The signed determinants at a point give its barycentric coordinates
after division by the doubled area. A positive lattice triangle of
doubled area greater than one has a nonvertex lattice point. For a
primitive edge, Bézout gives a point at lattice height one and translation
along the edge puts it in the triangle.
-/

@[expose] public section
namespace AlgorithmAnalysis.Lattice
open Taxicab
variable {a b c p q u v w : Point}

theorem rotate (a b c : Point) : triangle a b c = triangle b c a := by
  unfold triangle
  ring

theorem turn (a b c : Point) : triangle a b c = - triangle b a c := by
  unfold triangle
  ring

theorem area_sum (a b c p : Point) :
    triangle a b c = triangle a b p + triangle b c p + triangle c a p := by
  unfold triangle
  ring

theorem area_edges (a b c : Point) :
    triangle a b c = det a b + det b c + det c a := by
  unfold triangle det
  ring

theorem barycentric (a b c p : Point) :
    triangle a b c * (p.1-a.1) = triangle c a p * (b.1-a.1) + triangle a b p * (c.1-a.1) ∧
    triangle a b c * (p.2-a.2) = triangle c a p * (b.2-a.2) + triangle a b p * (c.2-a.2) := by
  unfold triangle
  constructor <;> ring

theorem weighted (a b c p u v : Point) :
    triangle a b c * triangle u v p =
      triangle b c p * triangle u v a + triangle c a p * triangle u v b +
      triangle a b p * triangle u v c := by
  unfold triangle
  ring

theorem normal (a b c p x : Point) :
    triangle b c p * triangle a p x + triangle c a p * triangle b p x +
      triangle a b p * triangle c p x = 0 := by
  unfold triangle
  ring

@[simp] theorem repeat_left (a b : Point) : triangle a b a = 0 := by simp [triangle]

@[simp] theorem repeat_right (a b : Point) : triangle a b b = 0 := by
  rw [rotate, rotate]
  simp

theorem distinct (h : 0 < triangle a b c) : a ≠ b := by
  rintro rfl
  simp [triangle] at h

theorem vertex (h : 0 < triangle a b c)
    (u : triangle a b p = 0) (v : triangle c a p = 0) : p = a := by
  obtain ⟨x,y⟩ := barycentric a b c p
  rw [u,v,zero_mul,zero_mul,add_zero] at x y
  have eq (t : ℤ) (ht : triangle a b c * t = 0) : t = 0 :=
    mul_left_cancel₀ h.ne' (by rwa [mul_zero])
  exact Prod.ext (sub_eq_zero.mp (eq _ x)) (sub_eq_zero.mp (eq _ y))

def closed (a b c : Point) : Set Point :=
  {p | 0 ≤ triangle a b p ∧ 0 ≤ triangle b c p ∧ 0 ≤ triangle c a p}

theorem cycle (a b c : Point) : closed a b c = closed b c a := by
  ext p
  simp only [closed, Set.mem_ofPred_eq]
  tauto

theorem edge (h : 0 < triangle a b c) :
    p ∈ closed a b c ∧ triangle a b p = 0 ↔ p ∈ segment a b := by
  constructor
  · rintro ⟨⟨_,v,w⟩,u⟩
    obtain ⟨x,y⟩ := barycentric a b c p
    have := area_sum a b c p
    exact ⟨_,_,h,w,by omega,by simpa [u] using x,by simpa [u] using y⟩
  · intro hp
    have e := collinear hp
    obtain ⟨m,r,hm,lo,hi,x,y⟩ := hp
    have right : m*triangle c a p = r*triangle a b c := by
      rw [turn c a p, mul_neg, triangle, mul_sub, mul_left_comm, y, mul_left_comm m, x]
      unfold triangle
      ring
    refine ⟨⟨e.ge, ?_, ?_⟩,e⟩
    · apply le_of_mul_le_mul_left _ hm
      have bound := mul_le_mul_of_nonneg_right hi h.le
      rw [area_sum a b c p, e] at bound right
      rw [← right] at bound
      linarith
    · apply le_of_mul_le_mul_left _ hm
      rw [mul_zero,right]
      exact mul_nonneg lo h.le

theorem edge_subset (h : 0 < triangle a b c) : segment a b ⊆ closed a b c :=
  fun _ hp => ((edge h).mpr hp).1

theorem encloses (h : 0 < triangle a b c) (hp : p ∈ closed a b c)
    (ha : 0 ≤ triangle u v a) (hb : 0 ≤ triangle u v b) (hc : 0 ≤ triangle u v c) :
    0 ≤ triangle u v p := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_zero, weighted]
  exact add_nonneg (add_nonneg (mul_nonneg hp.2.1 ha) (mul_nonneg hp.2.2 hb))
    (mul_nonneg hp.1 hc)

theorem subtriangle (h : 0 < triangle a b c)
    (ha : a ∈ closed u v w) (hb : b ∈ closed u v w) (hc : c ∈ closed u v w) :
    closed a b c ⊆ closed u v w := fun _ hp =>
  ⟨encloses h hp ha.1 hb.1 hc.1, encloses h hp ha.2.1 hb.2.1 hc.2.1,
    encloses h hp ha.2.2 hb.2.2 hc.2.2⟩

theorem vertices (h : 0 < triangle a b c) :
    a ∈ closed a b c ∧ b ∈ closed a b c ∧ c ∈ closed a b c := by
  refine ⟨edge_subset h (start_mem _ _),edge_subset h (end_mem _ _),?_⟩
  rw [cycle]
  exact edge_subset ((rotate a b c) ▸ h) (end_mem _ _)

theorem unit_height (h : steps a b = 1) : ∃ p, triangle a b p = 1 := by
  refine ⟨(a.1-Int.gcdB (b.1-a.1) (b.2-a.2), a.2+Int.gcdA (b.1-a.1) (b.2-a.2)),?_⟩
  have key : (steps a b : ℤ) = 1 := by rw [h]; rfl
  rw [steps, Int.gcd_eq_gcd_ab] at key
  simp only [triangle]
  linarith

def along (a b p : Point) (t : ℤ) : Point :=
  (p.1+t*(b.1-a.1),p.2+t*(b.2-a.2))

theorem translate (a b c p : Point) (t : ℤ) :
    triangle a b (along a b p t) = triangle a b p ∧
    triangle c a (along a b p t) = triangle c a p + t * triangle a b c := by
  unfold triangle along
  constructor <;> dsimp only <;> ring

theorem rotated (h : 0 < triangle a b c) : 0 < triangle b c a := by rwa [← rotate]

structure Extra (a b c p : Point) : Prop where
  inside : p ∈ closed a b c
  left : p ≠ a
  middle : p ≠ b
  right : p ≠ c

theorem Extra.rotate (e : Extra a b c p) : Extra b c a p :=
  ⟨by rw [← cycle]; exact e.inside, e.middle, e.right, e.left⟩

theorem extra_point (h : 1 < triangle a b c) : ∃ p, Extra a b c p := by
  have pos : 0 < triangle a b c := by omega
  have ne := distinct pos
  by_cases primitive : steps a b = 1
  · obtain ⟨q,hq⟩ := unit_height primitive
    let t := -(triangle c a q / triangle a b c)
    let p := along a b q t
    obtain ⟨e,v⟩ := translate a b c q t
    change triangle a b p = _ at e
    change triangle c a p = _ at v
    rw [hq] at e
    have rem : triangle c a p = triangle c a q % triangle a b c := by
      rw [v,Int.emod_def]
      unfold t
      ring
    have lo := Int.emod_nonneg (triangle c a q) pos.ne'
    have hi := Int.emod_lt_of_pos (triangle c a q) pos
    have := area_sum a b c p
    refine ⟨p,⟨by omega,by omega,by omega⟩,?_,?_,?_⟩
    · intro eq; rw [eq,repeat_left] at e; omega
    · intro eq; rw [eq,repeat_right] at e; omega
    · intro eq; rw [eq] at e; omega
  · have gp := steps_pos ne
    have mem : point a b 1 ∈ segment a b := point_mem ne (by omega)
    refine ⟨point a b 1, edge_subset pos mem, ?_, ?_, ?_⟩
    · intro e
      have := point_injective ne (e.trans (first_point a b).symm)
      omega
    · intro e
      exact primitive (point_injective ne ((last_point a b).trans e.symm))
    · intro e
      rw [e] at mem
      exact pos.ne' (collinear mem)

theorem unit_side (h : triangle a b c = 1) : steps a b = 1 := by
  have ht := steps_dvd a b c
  rw [h] at ht
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ht)

theorem unit_closed (h : triangle a b c = 1) : closed a b c = {a,b,c} := by
  have pos : 0 < triangle a b c := by omega
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u,v,w⟩
    have := area_sum a b c p
    by_cases hz : triangle a b p = 0
    · by_cases hw : triangle c a p = 0
      · exact Or.inl (vertex pos hz hw)
      · exact Or.inr (Or.inl (vertex (rotated pos) (by omega) hz))
    · exact Or.inr (Or.inr (vertex (rotated (rotated pos)) (by omega) (by omega)))
  · rintro (rfl|rfl|rfl)
    · exact (vertices pos).1
    · exact (vertices pos).2.1
    · exact (vertices pos).2.2

end AlgorithmAnalysis.Lattice
