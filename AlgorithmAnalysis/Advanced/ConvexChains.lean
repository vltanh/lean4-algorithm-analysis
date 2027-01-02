module
public import AlgorithmAnalysis.Advanced.Taxicab
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support directions on convex chains

A lower chain advances in lexicographic order. Consecutive edge
directions turn counterclockwise, possibly through a zero angle.
Reflecting the upper chain through the origin gives another lower
chain. This representation admits vertical edges and collinear sites.
-/

@[expose] public section
namespace AlgorithmAnalysis.ConvexChains
open Taxicab
variable {a b c d e x : Point} {xs ys : List Point} {α β : ℝ}

def Forward (d : Point) : Prop := 0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2)

def Turns (d a : Point) : List Point → Prop
  | [] => True
  | b::_ => 0 ≤ det d (b-a)

def Chain : Point → List Point → Prop
  | _,[] => True
  | a,b::xs => Forward (b-a) ∧ Turns (b-a) b xs ∧ Chain b xs

theorem Chain.step (h : Chain a (b::xs)) : Forward (b-a) := h.1
theorem Chain.turn (h : Chain a (b::xs)) : Turns (b-a) b xs := h.2.1
theorem Chain.tail (h : Chain a (b::xs)) : Chain b xs := h.2.2

noncomputable def score (α β : ℝ) (p : Point) := α*p.1 + β*p.2

@[simp] theorem score_add (α β : ℝ) (a b : Point) :
    score α β (a+b) = score α β a + score α β b := by
  simp only [score, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

@[simp] theorem score_sub (α β : ℝ) (a b : Point) :
    score α β (a-b) = score α β a - score α β b := by
  simp only [score, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

@[simp] theorem score_neg (α β : ℝ) (a : Point) : score α β (-a) = -score α β a := by
  simp only [score, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

@[simp] theorem score_opposite (α β : ℝ) (a : Point) :
    score (-α) (-β) a = -score α β a := by
  unfold score
  ring

theorem edge_identity (α β : ℝ) (d e : Point) :
    (d.1 : ℝ) * score α β e = e.1 * score α β d + β * det d e := by
  simp only [score, det, Int.cast_sub, Int.cast_mul]
  ring

theorem Forward.nonneg (h : Forward d) : 0 ≤ d.1 := by unfold Forward at h; omega

/-- Decreasing scores continue to decrease as the edge direction advances. -/
theorem descent (down : β ≤ 0) (hd : Forward d) (he : Forward e)
    (turn : 0 ≤ det d e) (low : score α β d ≤ 0) : score α β e ≤ 0 := by
  rcases hd with dx | ⟨dx,dy⟩
  · have ex : (0 : ℝ) ≤ e.1 := by exact_mod_cast he.nonneg
    have pos : (0 : ℝ) < d.1 := by exact_mod_cast dx
    have tilt : (0 : ℝ) ≤ det d e := by exact_mod_cast turn
    apply le_of_mul_le_mul_left _ pos
    rw [edge_identity, mul_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ex low)
      (mul_nonpos_of_nonpos_of_nonneg down tilt)
  · have zero : e.1 = 0 := by
      rw [det,dx,zero_mul,zero_sub] at turn
      have := he.nonneg
      have : e.1 ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero]; omega) dy
      omega
    have ey : 0 < e.2 := by unfold Forward at he; omega
    rw [score,zero,Int.cast_zero,mul_zero,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg down (by exact_mod_cast ey.le)

theorem downhill (down : β ≤ 0) (h : Chain a (b::xs)) (le : score α β b ≤ score α β a)
    (hx : x ∈ a::b::xs) : score α β x ≤ score α β a := by
  induction xs generalizing a b with
  | nil => simp at hx; rcases hx with rfl|rfl <;> simp [le]
  | cons c xs ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    have step := descent down h.step h.tail.step h.turn
      (show score α β (b-a) ≤ 0 by rw [score_sub]; exact sub_nonpos.mpr le)
    rw [score_sub] at step
    exact (ih h.tail (sub_nonpos.mp step) hx).trans le

theorem uphill (up : 0 ≤ β) (h : Chain a (b::xs)) (le : score α β a ≤ score α β b)
    (hx : x ∈ a::b::xs) : score α β x ≤ score α β (xs.getLastD b) := by
  induction xs generalizing a b x with
  | nil => simp at hx; rcases hx with rfl|rfl <;> simp [le]
  | cons c xs ih =>
    have step := descent (neg_nonpos.mpr up) h.step h.tail.step h.turn
      (show score (-α) (-β) (b-a) ≤ 0 by simpa using le)
    have next : score α β b ≤ score α β c := by simpa using step
    rw [List.getLastD_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le.trans (ih h.tail next List.mem_cons_self)
    exact ih h.tail next hx

theorem ends (up : 0 ≤ β) (h : Chain a xs) (hx : x ∈ a::xs) :
    score α β x ≤ score α β a ∨ score α β x ≤ score α β (xs.getLastD a) := by
  induction xs generalizing a with
  | nil => simp at hx; simp [hx]
  | cons b xs ih =>
    rw [List.getLastD_cons]
    rcases le_total (score α β a) (score α β b) with lo | hi
    · exact Or.inr (uphill up h lo hx)
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inl le_rfl
    · exact (ih h.tail hx).imp (fun le => le.trans hi) id

structure Path where
  first : Point
  rest : List Point
  deriving Repr

def Path.nodes (p : Path) := p.first :: p.rest
def Path.last (p : Path) := p.rest.getLastD p.first
def Path.mirror (p : Path) : Path := ⟨-p.first,p.rest.map Neg.neg⟩

@[simp] theorem Path.mirror_mirror (p : Path) : p.mirror.mirror = p := by
  simp [mirror]

@[simp] theorem Path.mirror_last (p : Path) : p.mirror.last = -p.last := List.getLastD_map

theorem Path.mirror_nodes (p : Path) : p.mirror.nodes = p.nodes.map Neg.neg := rfl

theorem Path.last_mem (p : Path) : p.last ∈ p.nodes := by
  obtain ⟨a,xs⟩ := p
  change xs.getLastD a ∈ a::xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih x)

structure Hull where
  lower : Path
  upper : Path
  deriving Repr

def Hull.nodes (p : Hull) := p.lower.nodes ++ p.upper.nodes
def Hull.mirror (p : Hull) : Hull := ⟨p.upper.mirror,p.lower.mirror⟩
def Hull.edges (p : Hull) := p.lower.rest.length + p.upper.rest.length

structure Valid (p : Hull) : Prop where
  lower : Chain p.lower.first p.lower.rest
  upper : Chain p.upper.mirror.first p.upper.mirror.rest
  left : p.lower.first = p.upper.last
  right : p.upper.first = p.lower.last

variable {p : Hull}

theorem Valid.mirror (h : Valid p) : Valid p.mirror := by
  refine ⟨h.upper, ?_, ?_, ?_⟩
  · simpa [Hull.mirror] using h.lower
  · simp only [Hull.mirror, Path.mirror_last, ← h.right]; rfl
  · simp only [Hull.mirror, Path.mirror_last, ← h.left]; rfl

theorem Hull.mirror_mem (h : x ∈ p.nodes) : -x ∈ p.mirror.nodes := by
  rw [nodes,mirror, Path.mirror_nodes, Path.mirror_nodes,List.mem_append]
  exact (List.mem_append.mp h).symm.imp (List.mem_map_of_mem) (List.mem_map_of_mem)

theorem lower_support (h : Valid p) (down : β ≤ 0) (hx : x ∈ p.nodes) (α : ℝ) :
    ∃ y ∈ p.lower.nodes, score α β x ≤ score α β y := by
  rcases List.mem_append.mp hx with m|m
  · exact ⟨_,m,le_rfl⟩
  have neg : -x ∈ p.upper.mirror.nodes := by
    rw [Path.mirror_nodes]; exact List.mem_map_of_mem m
  have slopes := ends (α := -α) (neg_nonneg.mpr down) h.upper neg
  change score _ _ _ ≤ score _ _ (-p.upper.first) ∨
    score _ _ _ ≤ score _ _ p.upper.mirror.last at slopes
  simp only [score_opposite, score_neg, neg_neg, Path.mirror_last, ← h.left, h.right] at slopes
  rcases slopes with lt|lt
  · exact ⟨_,p.lower.last_mem,lt⟩
  · exact ⟨_,List.mem_cons_self,lt⟩

theorem upper_support (h : Valid p) (up : 0 ≤ β) (hx : x ∈ p.nodes) (α : ℝ) :
    ∃ y ∈ p.upper.mirror.nodes, score α β x ≤ score α β (-y) := by
  obtain ⟨y,hy,le⟩ := lower_support h.mirror (neg_nonpos.mpr up) (Hull.mirror_mem hx) (-α)
  exact ⟨y,hy,by simpa using le⟩

end AlgorithmAnalysis.ConvexChains
