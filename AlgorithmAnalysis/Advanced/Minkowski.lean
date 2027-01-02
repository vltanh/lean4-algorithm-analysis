module
public import AlgorithmAnalysis.Advanced.EdgeMerge
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Minkowski addition by edge direction

Merge the lower chains and then the reflected upper chains. The
output is again a pair of convex chains. Its support in every direction
equals the sum of the input supports, which determines the entire
real convex polygon.
-/

@[expose] public section
namespace AlgorithmAnalysis.ConvexChains
open Taxicab Measured
open scoped Pointwise
variable {p q : Hull} {x y z : Point}

/-- The result includes any collinear vertices from tied edge directions. -/
def minkowski (p q : Hull) :=
  (sumPath p.lower q.lower).bind fun lo =>
    (sumPath p.upper.mirror q.upper.mirror).map fun hi => (⟨lo,hi.mirror⟩ : Hull)

@[simp] theorem sum_first (a b : Path) : (sumPath a b).value.first = a.first + b.first := rfl

theorem minkowski_valid (hp : Valid p) (hq : Valid q) : Valid (minkowski p q).value := by
  constructor
  · exact path_chain hp.lower hq.lower
  · simpa only [minkowski, Measured.bind, Measured.map, Path.mirror_mirror] using
      path_chain hp.upper hq.upper
  · simp only [minkowski, Measured.bind, Measured.map, sum_first, Path.mirror_last, path_last,
      neg_add, neg_neg, hp.left, hq.left]
  · simp only [minkowski, Measured.bind, Measured.map, path_last, ← hp.right, ← hq.right]
    change -((sumPath _ _).value.first) = _
    rw [sum_first]
    change -(-p.upper.first + -q.upper.first) = _
    simp [add_comm]

theorem minkowski_cost (p q : Hull) :
    (minkowski p q).cost = p.edges + q.edges ∧
    (minkowski p q).value.edges = p.edges + q.edges := by
  simp only [minkowski, Measured.bind, Measured.map, Hull.edges,
    (path_cost _ _).1, Path.mirror, List.length_map, (path_cost _ _).2]
  constructor <;> omega

theorem minkowski_mem (h : z ∈ (minkowski p q).value.nodes) :
    ∃ x ∈ p.nodes, ∃ y ∈ q.nodes, x+y = z := by
  rcases List.mem_append.mp h with lo|hi
  · obtain ⟨x,hx,y,hy,rfl⟩ := path_mem (p := p.lower) (q := q.lower) lo
    exact ⟨x,List.mem_append_left _ hx,y,List.mem_append_left _ hy,rfl⟩
  · change z ∈ (sumPath p.upper.mirror q.upper.mirror).value.mirror.nodes at hi
    rw [Path.mirror_nodes] at hi
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hi
    obtain ⟨x,hx,y,hy,rfl⟩ := path_mem mt
    rw [Path.mirror_nodes] at hx hy
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hy
    exact ⟨a,List.mem_append_right _ ma,b,List.mem_append_right _ mb,by simp [add_comm]⟩

theorem minkowski_support (hp : Valid p) (hq : Valid q)
    (mx : x ∈ p.nodes) (my : y ∈ q.nodes) (α β : ℝ) :
    ∃ z ∈ (minkowski p q).value.nodes, score α β (x+y) ≤ score α β z := by
  rcases le_total β 0 with down|up
  · obtain ⟨a,ma,sa⟩ := lower_support hp down mx α
    obtain ⟨b,mb,sb⟩ := lower_support hq down my α
    obtain ⟨z,mz,le⟩ := path_support down hp.lower hq.lower ma mb α
    refine ⟨z,List.mem_append_left _ mz,le_trans ?_ le⟩
    simpa only [score_add] using add_le_add sa sb
  · obtain ⟨a,ma,sa⟩ := upper_support hp up mx α
    obtain ⟨b,mb,sb⟩ := upper_support hq up my α
    obtain ⟨z,mz,le⟩ := path_support (neg_nonpos.mpr up) hp.upper hq.upper ma mb (-α)
    refine ⟨-z,List.mem_append_right _ (List.mem_map_of_mem mz),?_⟩
    simp only [score_neg, score_opposite, score_add] at sa sb le ⊢
    linarith

def embed (p : Point) : ℝ × ℝ := (p.1,p.2)

theorem embed_add (a b : Point) : embed (a+b) = embed a + embed b := by
  ext <;> simp [embed]

def sites (xs : List Point) : Set (ℝ × ℝ) := embed '' {x | x ∈ xs}

noncomputable def body (xs : List Point) := convexHull ℝ (sites xs)

theorem linear_score (f : (ℝ × ℝ) →L[ℝ] ℝ) (p : Point) :
    f (embed p) = score (f (1,0)) (f (0,1)) p := by
  have decompose : embed p = (p.1 : ℝ) • ((1,0) : ℝ × ℝ) + (p.2 : ℝ) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp [embed]
  rw [decompose, map_add, map_smul, map_smul, score]
  simp [mul_comm]

/-- No real linear functional strictly separates a dominated point
from the convex hull of the candidate vertices. -/
theorem in_body {xs : List Point}
    (support : ∀ α β, ∃ y ∈ xs, score α β x ≤ score α β y) : embed x ∈ body xs := by
  have finite : (sites xs).Finite := (List.finite_toSet xs).image embed
  by_contra bad
  obtain ⟨f,u,all,lt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (sites xs)) (finite.isClosed_convexHull ℝ) bad
  obtain ⟨y,hy,le⟩ := support (f (1,0)) (f (0,1))
  have bound := all (embed y) (subset_convexHull ℝ (sites xs) ⟨y,hy,rfl⟩)
  rw [linear_score] at lt bound
  exact (lt.trans_le le).not_ge bound.le

theorem minkowski_spec (hp : Valid p) (hq : Valid q) :
    body (minkowski p q).value.nodes = body p.nodes + body q.nodes := by
  unfold body
  rw [← convexHull_add]
  apply Set.Subset.antisymm
  · apply convexHull_mono
    rintro _ ⟨z,mz,rfl⟩
    obtain ⟨x,mx,y,my,rfl⟩ := minkowski_mem mz
    exact Set.mem_add.mpr ⟨embed x,⟨_,mx,rfl⟩,embed y,⟨_,my,rfl⟩,(embed_add x y).symm⟩
  · refine convexHull_min ?_ (convex_convexHull _ _)
    intro z mz
    obtain ⟨_,⟨x,mx,rfl⟩,_,⟨y,my,rfl⟩,rfl⟩ := Set.mem_add.mp mz
    rw [← embed_add]
    exact in_body (minkowski_support hp hq mx my)

end AlgorithmAnalysis.ConvexChains
