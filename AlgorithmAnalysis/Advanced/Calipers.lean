module
public import AlgorithmAnalysis.Advanced.IntegerHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotating calipers for Euclidean diameter

Scan the lower chain against the reflected upper chain. Their sums
give candidate differences between input points. For any difference,
one of its two orientations points down. In that direction the scan
attains a projection at least as large as that of the difference itself.
-/

@[expose] public section
namespace AlgorithmAnalysis.ConvexChains
open Taxicab Measured
variable {a b u v x y : Point} {z : Pair} {xs : List Point} {p : Hull}

def squared (p : Point) := p.1 ^ 2 + p.2 ^ 2
def distanceSq (x y : Point) := squared (x-y)
def endpoints (z : Pair) : Pair := (z.1, -z.2)

theorem distanceSq_comm (x y : Point) : distanceSq x y = distanceSq y x := by
  simp only [distanceSq,squared,Prod.fst_sub,Prod.snd_sub]
  ring

theorem candidate_sq (z : Pair) :
    distanceSq (endpoints z).1 (endpoints z).2 = squared (combine z) := by
  simp [distanceSq,endpoints,sub_neg_eq_add,combine]

theorem projection_le (h : score u.1 u.2 u ≤ score u.1 u.2 v) :
    squared u ≤ squared v := by
  unfold score at h
  have le : (u.1 : ℝ)^2 + (u.2 : ℝ)^2 ≤ (v.1 : ℝ)^2 + (v.2 : ℝ)^2 := by
    nlinarith [sq_nonneg ((v.1 : ℝ)-u.1), sq_nonneg ((v.2 : ℝ)-u.2)]
  exact_mod_cast le

def candidates (p : Hull) :=
  pairs p.lower.first p.lower.rest p.upper.mirror.first p.upper.mirror.rest

theorem candidate_mem (m : z ∈ candidates p) :
    (endpoints z).1 ∈ p.nodes ∧ (endpoints z).2 ∈ p.nodes := by
  obtain ⟨lo,hi⟩ := pair_mem m
  refine ⟨List.mem_append_left _ lo,List.mem_append_right _ ?_⟩
  change z.2 ∈ p.upper.mirror.nodes at hi
  rw [Path.mirror_nodes] at hi
  obtain ⟨b,mb,hb⟩ := List.mem_map.mp hi
  simpa only [endpoints,← hb,neg_neg] using mb

theorem candidate_down (h : Prepared xs p) (mx : x ∈ xs) (my : y ∈ xs)
    (down : (x-y).2 ≤ 0) : ∃ z ∈ candidates p, distanceSq x y ≤ squared (combine z) := by
  let α : ℝ := (x-y).1
  let β : ℝ := (x-y).2
  have sign : β ≤ 0 := by unfold β; exact_mod_cast down
  obtain ⟨a,ma,la⟩ := h.support α β x mx
  obtain ⟨b,mb,lb⟩ := h.support (-α) (-β) y my
  obtain ⟨u,mu,lu⟩ := lower_support h.valid sign ma α
  obtain ⟨v,mv,lv⟩ := upper_support h.valid (neg_nonneg.mpr sign) mb (-α)
  obtain ⟨z,mz,lz⟩ := walk_support sign h.valid.lower h.valid.upper mu mv α
  refine ⟨z,mz,projection_le (le_trans ?_ lz)⟩
  change score α β (x-y) ≤ score α β (u+v)
  simp only [score_sub,score_add,score_opposite,score_neg] at lb lv ⊢
  linarith

theorem candidate_exists (h : Prepared xs p) (mx : x ∈ xs) (my : y ∈ xs) :
    ∃ z ∈ candidates p, distanceSq x y ≤ squared (combine z) := by
  rcases le_total x.2 y.2 with down|up
  · exact candidate_down h mx my (sub_nonpos.mpr down)
  · rw [distanceSq_comm]
    exact candidate_down h my mx (sub_nonpos.mpr up)

def better (z w : Pair) := if squared (combine z) < squared (combine w) then w else z

theorem best_spec (z : Pair) (zs : List Pair) :
    let m := zs.foldl better z
    m ∈ z::zs ∧ ∀ t ∈ z::zs, squared (combine t) ≤ squared (combine m) := by
  induction zs generalizing z with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨top,le⟩ := ih (better z w)
    simp only [List.foldl_cons]
    constructor
    · rcases List.mem_cons.mp top with eq|m
      · rw [eq]; unfold better; split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    intro t mt
    have step := le _ List.mem_cons_self
    simp only [List.mem_cons] at mt
    rcases mt with rfl|rfl|m
    · exact le_trans (by unfold better; split <;> omega) step
    · exact le_trans (by unfold better; split <;> omega) step
    · exact le _ (List.mem_cons_of_mem _ m)

inductive CaliperStep | advance | compare

def farthest (p : Hull) :=
  ((walk p.lower.first p.lower.rest p.upper.mirror.first p.upper.mirror.rest).reprice
    CaliperStep 1).bind fun zs =>
    (count CaliperStep better (p.lower.first,p.upper.mirror.first) zs).map endpoints

theorem farthest_cost (p : Hull) : (farthest p).cost = 2 * p.edges := by
  simp only [farthest,Measured.bind,Measured.map,reprice,count_exact,(walk_cost _ _ _ _).1,
    (walk_cost _ _ _ _).2,Hull.edges,Path.mirror,List.length_map]
  omega

structure Longest (xs : List Point) (z : Pair) : Prop where
  first : z.1 ∈ xs
  second : z.2 ∈ xs
  bound : ∀ x ∈ xs, ∀ y ∈ xs, distanceSq x y ≤ distanceSq z.1 z.2

theorem farthest_prepared (h : Prepared xs p) : Longest xs (farthest p).value := by
  simp only [farthest,Measured.bind,Measured.map,reprice,count_exact]
  obtain ⟨m,bound⟩ := best_spec (p.lower.first,p.upper.mirror.first)
    (walk p.lower.first p.lower.rest p.upper.mirror.first p.upper.mirror.rest).value
  obtain ⟨left,right⟩ := candidate_mem (p := p) m
  refine ⟨h.subset left,h.subset right,?_⟩
  intro x mx y my
  rw [candidate_sq]
  obtain ⟨z,mz,le⟩ := candidate_exists h mx my
  exact le.trans (bound z mz)

theorem farthest_spec (h : Valid p) : Longest p.nodes (farthest p).value :=
  farthest_prepared ⟨h,List.Subset.refl _,fun _ _ _ m => ⟨_,m,le_rfl⟩⟩

inductive DiameterStep | compare | inspect | advance

def diameter (a : Point) (xs : List Point) :=
  ((prepare a xs).reprice DiameterStep 1).bind fun p => (farthest p).reprice DiameterStep 1

theorem diameter_spec (a : Point) (xs : List Point) : Longest (a::xs) (diameter a xs).value :=
  farthest_prepared (prepare_spec a xs)

theorem diameter_cost (a : Point) (xs : List Point) :
    let n := xs.length + 1
    (diameter a xs).cost ≤ n * Nat.clog 2 n + 6*xs.length := by
  have := prepare_cost a xs
  simp only [diameter,Measured.bind,reprice,farthest_cost]
  omega

def position (x : Point) : List Point → Measured DiameterStep ℕ
  | [] => .pure 0
  | y::ys => (tick DiameterStep (y == x)).bind fun hit =>
    if hit then .pure 0 else (position x ys).map Nat.succ

theorem position_spec (x : Point) (xs : List Point) :
    (position x xs).value = xs.idxOf x ∧ (position x xs).cost ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y ys ih =>
    simp only [position,Measured.bind,tick_cost,tick_value,List.idxOf_cons,List.length_cons,beq_iff_eq]
    split
    · simp [Measured.pure]
    · simp only [Measured.map,ih.1]
      exact ⟨trivial,by omega⟩

/-- Two distinct positions even when all input sites coincide. -/
def indexed (a b : Point) (xs : List Point) :=
  (diameter a (b::xs)).bind fun z =>
    (tick DiameterStep (z.1 == z.2)).bind fun same =>
      if same then .pure (0,1)
      else (position z.1 (a::b::xs)).bind fun i =>
        (position z.2 (a::b::xs)).map fun j => (i,j)

structure LongestIndices (xs : List Point) (ij : ℕ × ℕ) : Prop where
  first : ij.1 < xs.length
  second : ij.2 < xs.length
  distinct : ij.1 ≠ ij.2
  longest : Longest xs (xs[ij.1],xs[ij.2])

theorem indexed_spec (a b : Point) (xs : List Point) :
    LongestIndices (a::b::xs) (indexed a b xs).value := by
  have h := diameter_spec a (b::xs)
  simp only [indexed,Measured.bind,tick_value,beq_iff_eq]
  split
  next same =>
    refine ⟨by simp [Measured.pure],by simp [Measured.pure],by simp [Measured.pure],?_⟩
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
    intro x mx y my
    have le := h.bound x mx y my
    simp only [same,distanceSq,sub_self] at le
    change distanceSq x y ≤ distanceSq a b
    refine le.trans ?_
    simp only [squared, Prod.fst_zero, Prod.snd_zero, distanceSq, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  next ne =>
    simp only [Measured.map,(position_spec _ _).1]
    have hi := List.idxOf_lt_length_of_mem h.first
    have hj := List.idxOf_lt_length_of_mem h.second
    refine ⟨hi,hj,?_,?_⟩
    · intro eq
      dsimp only at eq
      have e := List.getElem?_idxOf h.first
      rw [eq,List.getElem?_idxOf h.second] at e
      exact ne (Option.some.inj e.symm)
    · simpa only [List.getElem_idxOf hi,List.getElem_idxOf hj] using h

theorem indexed_cost (a b : Point) (xs : List Point) :
    let n := xs.length + 2
    (indexed a b xs).cost ≤ n * Nat.clog 2 n + 8*n - 5 := by
  have h := diameter_cost a (b::xs)
  obtain ⟨_,l⟩ := position_spec (diameter a (b::xs)).value.1 (a::b::xs)
  obtain ⟨_,r⟩ := position_spec (diameter a (b::xs)).value.2 (a::b::xs)
  simp only [List.length_cons] at h l r
  rw [show xs.length+1+1 = xs.length+2 from rfl] at h
  simp only [indexed,Measured.bind,tick_cost,tick_value,beq_iff_eq]
  split <;> simp only [Measured.pure,Measured.map] <;> omega

end AlgorithmAnalysis.ConvexChains
