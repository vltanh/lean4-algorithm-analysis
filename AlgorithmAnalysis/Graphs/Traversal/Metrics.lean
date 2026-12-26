module
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import AlgorithmAnalysis.Graphs.Traversal.Cost
public import AlgorithmAnalysis.Graphs.Traversal.Coverage

@[expose] public section

/-! # Graph distances from breadth-first search

A missing BFS label represents infinity. Distances follow directed arcs,
so a center minimizes the largest distance *from* it. The diameter of an
empty graph is zero and its radius is infinity. -/

namespace AlgorithmAnalysis.Search
open Bucket Finset

variable {n : ℕ} {a : Row n} {x y z : Fin n} {i j : ℕ}

/-- An unweighted walk of exactly the given number of arcs. -/
inductive Hops (a : Row n) (s : Fin n) : Fin n → ℕ → Prop
  | root : Hops a s s 0
  | step {u v k} : Hops a s u k → v ∈ a u → Hops a s v (k + 1)

theorem Hops.append (p : Hops a x y i) (q : Hops a y z j) : Hops a x z (i + j) := by
  induction q with
  | root => exact p
  | step _ e ih => exact .step ih e

theorem Hops.reverse (symm : ∀ u v, v ∈ a u → u ∈ a v) (p : Hops a x y i) :
    Hops a y x i := by
  induction p with
  | root => exact .root
  | step _ e ih =>
    rw [Nat.add_comm]
    exact (Hops.step .root (symm _ _ e)).append ih

theorem path_iff_hops : Path a x y ↔ ∃ k, Hops a x y k := by
  constructor
  · intro p
    induction p with
    | root => exact ⟨0, .root⟩
    | step _ e ih =>
      obtain ⟨k, q⟩ := ih
      exact ⟨_, .step q e⟩
  · rintro ⟨k, p⟩
    induction p with
    | root => exact .root
    | step _ e ih => exact .step ih e

theorem hops_iff_walk :
    Hops a x y i ↔ Walk ⟨fun _ => [], a⟩ [x] y i := by
  constructor
  · intro h
    induction h with
    | root => exact .root (by simp)
    | step _ e ih => exact .one ih e
  · intro h
    induction h with
    | root h => rw [List.mem_singleton.mp h]; exact .root
    | zero _ e _ => simp at e
    | one _ e ih => exact .step ih e

/-- BFS distances from a single source. -/
@[macro_inline] def distance (a : Row n) (x : Fin n) : Fin n → WithTop ℕ :=
  let d := (bfs a [x]).1
  fun y => d[y]

theorem distance_attained (h : distance a x y = ↑i) : Hops a x y i :=
  hops_iff_walk.mpr ((verified ⟨fun _ => [], a⟩ [x]).1 _ _ h)

theorem distance_le_iff :
    distance a x y ≤ ↑i ↔ ∃ k ≤ i, Hops a x y k := by
  constructor
  · intro h
    obtain ⟨k, eq, le⟩ := WithTop.le_coe_iff.mp h
    exact ⟨k, le, distance_attained eq⟩
  · rintro ⟨k, le, h⟩
    obtain ⟨d, lt, e⟩ := (verified ⟨fun _ => [], a⟩ [x]).2 _ _ (hops_iff_walk.mp h)
    exact WithTop.le_coe_iff.mpr ⟨d, e, lt.trans le⟩

theorem distance_finite_iff : distance a x y ≠ ⊤ ↔ Path a x y := by
  rw [path_iff_hops]
  constructor
  · intro h
    obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp h
    exact ⟨k, distance_attained eq.symm⟩
  · rintro ⟨k, p⟩
    exact ne_of_lt ((distance_le_iff.mpr ⟨k, le_rfl, p⟩).trans_lt (WithTop.coe_lt_top _))

theorem distance_triangle (a : Row n) (x y z : Fin n) :
    distance a x z ≤ distance a x y + distance a y z := by
  by_cases xy : distance a x y = ⊤
  · simp [xy]
  by_cases yz : distance a y z = ⊤
  · simp [yz]
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp xy
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp yz
  rw [← hi, ← hj, ← WithTop.coe_add]
  exact distance_le_iff.mpr ⟨_, le_rfl,
    (distance_attained hi.symm).append (distance_attained hj.symm)⟩

theorem distance_symm (symm : ∀ u v, v ∈ a u → u ∈ a v) (x y : Fin n) :
    distance a x y = distance a y x := by
  have h (u v : Fin n) : distance a u v ≤ distance a v u := by
    by_cases e : distance a v u = ⊤
    · simp [e]
    obtain ⟨k, eq⟩ := WithTop.ne_top_iff_exists.mp e
    rw [← eq]
    exact distance_le_iff.mpr ⟨k, le_rfl, (distance_attained eq.symm).reverse symm⟩
  exact le_antisymm (h x y) (h y x)

/-- The largest distance from each vertex, with one BFS row per source. -/
@[macro_inline] def eccentricity (a : Row n) :=
  cache fun x => univ.sup (distance a x)

def diameter (a : Row n) := univ.sup (eccentricity a)
def radius (a : Row n) := univ.inf (eccentricity a)

/-- All vertices minimizing eccentricity. When no vertex reaches every
vertex, all eccentricities are infinite and every vertex is a center. -/
def center (a : Row n) :=
  let e := eccentricity a
  let r := univ.inf e
  univ.filter fun x => e x = r

theorem eccentricity_le_iff :
    eccentricity a x ≤ ↑i ↔ ∀ y, ∃ k ≤ i, Hops a x y k := by
  simp [eccentricity, distance_le_iff]

theorem diameter_le_iff :
    diameter a ≤ ↑i ↔ ∀ x y, ∃ k ≤ i, Hops a x y k := by
  simp [diameter, eccentricity_le_iff]

theorem radius_le_iff :
    radius a ≤ ↑i ↔ ∃ x, ∀ y, ∃ k ≤ i, Hops a x y k := by
  rw [radius, Finset.inf_le_iff (WithTop.coe_lt_top _)]
  simp [eccentricity_le_iff]

theorem eccentricity_finite_iff :
    eccentricity a x ≠ ⊤ ↔ ∀ y, Path a x y := by
  rw [← WithTop.lt_top_iff_ne_top, eccentricity, cache_at, Finset.sup_lt_iff bot_lt_top]
  simp only [mem_univ, forall_const, WithTop.lt_top_iff_ne_top, distance_finite_iff]

theorem diameter_finite_iff : diameter a ≠ ⊤ ↔ ∀ x y, Path a x y := by
  rw [← WithTop.lt_top_iff_ne_top, diameter, Finset.sup_lt_iff bot_lt_top]
  simp only [mem_univ, forall_const, WithTop.lt_top_iff_ne_top, eccentricity_finite_iff]

/-- A directed graph has finite radius precisely when it has a source
from which every vertex can be reached. -/
theorem radius_finite_iff : radius a ≠ ⊤ ↔ ∃ x, ∀ y, Path a x y := by
  rw [← WithTop.lt_top_iff_ne_top, radius, Finset.inf_lt_iff]
  simp only [mem_univ, true_and, WithTop.lt_top_iff_ne_top, eccentricity_finite_iff]

theorem center_iff : x ∈ center a ↔ ∀ y, eccentricity a x ≤ eccentricity a y := by
  simp only [center, mem_filter, mem_univ, true_and]
  exact ⟨fun h y => h.le.trans (inf_le (mem_univ y)),
    fun h => le_antisymm (Finset.le_inf fun y _ => h y) (inf_le (mem_univ x))⟩

theorem center_nonempty (a : Row n) (hn : 0 < n) : (center a).Nonempty := by
  obtain ⟨x, _, e⟩ := exists_mem_eq_inf univ ⟨⟨0, hn⟩, mem_univ _⟩ (eccentricity a)
  exact ⟨x, center_iff.mpr fun y => e.ge.trans (inf_le (mem_univ y))⟩

theorem radius_le_diameter (a : Row n) (hn : 0 < n) : radius a ≤ diameter a :=
  (inf_le (mem_univ (⟨0, hn⟩ : Fin n))).trans (le_sup (mem_univ _))

/-- For undirected graphs a route through a center bounds the diameter by
twice the radius. Disconnected graphs use the same extended inequalities. -/
theorem diameter_le_twice_radius (symm : ∀ u v, v ∈ a u → u ∈ a v) :
    diameter a ≤ radius a + radius a := by
  apply Finset.sup_le
  intro u _
  obtain ⟨c, _, e⟩ := exists_mem_eq_inf univ ⟨u, mem_univ _⟩ (eccentricity a)
  rw [radius, e]
  simp only [eccentricity, cache_at]
  apply Finset.sup_le
  intro v _
  refine (distance_triangle a u c v).trans ?_
  rw [distance_symm symm u c]
  exact add_le_add (le_sup (mem_univ u)) (le_sup (mem_univ v))

/-- Record only queue events. The row is materialized before any lookups. -/
def distanceRow (a : Row n) (s : Fin n) :=
  (Bounds.traverse ⟨fun _ => [], a⟩ [s]).map fun d => fun y : Fin n => (d[y] : WithTop ℕ)

theorem distanceRow_spec (a : Row n) (s : Fin n) :
    (distanceRow a s).Ensures (1 + 2 * arcs ⟨fun _ => [], a⟩) (· = distance a s) :=
  ⟨(Bounds.traverse_spec ⟨fun _ => [], a⟩ [s]).1, rfl⟩

/-- Retain only the eccentricity of each source. The table is shared by
the radius, diameter and center computations. -/
def eccentricities (a : Row n) :=
  Measured.tabulate fun s => (distanceRow a s).map fun d => univ.sup d

theorem eccentricities_spec (a : Row n) :
    (eccentricities a).Ensures (n * (1 + 2 * arcs ⟨fun _ => [], a⟩))
      (· = eccentricity a) := by
  apply Measured.tabulate_uniform
  intro i
  exact ⟨(distanceRow_spec a i).1, by simp [eccentricity, Measured.map, (distanceRow_spec a i).2]⟩

/-- Directed radius, diameter and all minimizing sources in a single batch. -/
def metrics (a : Row n) :=
  (eccentricities a).map fun e =>
    let r := univ.inf e
    (r, univ.sup e, univ.filter fun x => e x = r)

theorem metrics_spec (a : Row n) :
    (metrics a).Ensures (n * (1 + 2 * arcs ⟨fun _ => [], a⟩))
      (· = (radius a, diameter a, center a)) := by
  refine ⟨(eccentricities_spec a).1, ?_⟩
  simp only [metrics, Measured.map, (eccentricities_spec a).2, radius, diameter, center]

end AlgorithmAnalysis.Search
