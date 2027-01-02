module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Two projection ranges suffice for exact planar Manhattan diameter. -/
@[expose] public section
namespace AlgorithmAnalysis.Taxicab
open Measured
abbrev Point := ℤ × ℤ
def plus (p : Point) := p.1+p.2
def minus (p : Point) := p.1-p.2
def dist (p q : Point) := |p.1-q.1|+|p.2-q.2|

theorem projections (p q : Point) :
    dist p q = max (max (plus p-plus q) (plus q-plus p))
      (max (minus p-minus q) (minus q-minus p)) := by
  simp only [dist,plus,minus,abs_eq_max_neg]
  omega

inductive Test | comparison
abbrev Span := ℤ × ℤ

def extremes (f : Point → ℤ) (p : Point) : List Point → Measured Test Span
  | [] => .pure (f p,f p)
  | x::xs => (extremes f p xs).bind fun z =>
    ⟨(min (f x) z.1,max (f x) z.2),2⟩

structure Bounds (f : Point → ℤ) (xs : List Point) (z : Span) : Prop where
  lo : ∃ x ∈ xs, f x = z.1
  hi : ∃ x ∈ xs, f x = z.2
  both : ∀ x ∈ xs, z.1 ≤ f x ∧ f x ≤ z.2

theorem extremes_spec (f : Point → ℤ) (p : Point) (xs : List Point) :
    Bounds f (p::xs) (extremes f p xs).value ∧
    (extremes f p xs).cost = 2*xs.length := by
  induction xs with
  | nil =>
    exact ⟨⟨⟨p,by simp,rfl⟩,⟨p,by simp,rfl⟩,by simp [extremes,Measured.pure]⟩,rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨⟨x,xm,xe⟩,⟨y,ym,ye⟩,b⟩,c⟩ := ih
    have mem : ∀ u ∈ p::xs, u ∈ p::a::xs := by simp; grind
    simp only [extremes,Measured.bind,c,List.length_cons,Nat.mul_succ]
    refine ⟨⟨?_,?_,?_⟩,trivial⟩
    · by_cases h : f a ≤ f x
      · exact ⟨a,by simp,by dsimp; omega⟩
      · exact ⟨x,mem x xm,by dsimp; omega⟩
    · by_cases h : f y ≤ f a
      · exact ⟨a,by simp,by dsimp; omega⟩
      · exact ⟨y,mem y ym,by dsimp; omega⟩
    · intro u h
      dsimp
      by_cases eq : u=a
      · subst u; omega
      · have := b u (by simpa [eq] using h)
        omega

def diameter : List Point → Measured Test ℤ
  | [] => .pure 0
  | p::xs => (extremes plus p xs).bind fun r => (extremes minus p xs).bind fun s =>
    tick Test (max (r.2-r.1) (s.2-s.1))

theorem diameter_spec (p : Point) (xs : List Point) :
    let z := diameter (p::xs)
    z.cost = 4*xs.length+1 ∧
    (∀ x ∈ p::xs, ∀ y ∈ p::xs, dist x y ≤ z.value) ∧
    (∃ x ∈ p::xs, ∃ y ∈ p::xs, dist x y = z.value) := by
  obtain ⟨⟨⟨x,xm,xe⟩,⟨y,ym,ye⟩,b⟩,c⟩ := extremes_spec plus p xs
  obtain ⟨⟨⟨u,um,ue⟩,⟨v,vm,ve⟩,d⟩,e⟩ := extremes_spec minus p xs
  let r := (extremes plus p xs).value
  let s := (extremes minus p xs).value
  have up : ∀ i ∈ p::xs, ∀ j ∈ p::xs, dist i j ≤ max (r.2-r.1) (s.2-s.1) := by
    intro i hi j hj
    have := b i hi
    have := b j hj
    have := d i hi
    have := d j hj
    rw [projections]
    unfold r s
    omega
  simp only [diameter,Measured.bind,tick,c,e]
  refine ⟨by omega,up,?_⟩
  by_cases h : s.2-s.1 ≤ r.2-r.1
  · refine ⟨x,xm,y,ym,le_antisymm (up x xm y ym) ?_⟩
    rw [projections]
    unfold s r at h
    omega
  · refine ⟨u,um,v,vm,le_antisymm (up u um v vm) ?_⟩
    rw [projections]
    unfold s r at h
    omega

/-- Twice signed area, defined by a fan about any base point. -/
def det (p q : Point) := p.1*q.2 - p.2*q.1
def triangle (o p q : Point) :=
  (p.1-o.1)*(q.2-o.2) - (p.2-o.2)*(q.1-o.1)

def fan (o first : Point) : Point → List Point → ℤ
  | p,[] => triangle o p first
  | p,q::qs => triangle o p q + fan o first q qs

inductive Product | determinant
def edges (first : Point) : Point → List Point → Measured Product ℤ
  | p,[] => tick Product (det p first)
  | p,q::qs => (tick Product (det p q)).bind fun t => (edges first q qs).map (t+·)

theorem telescope (o first p : Point) (xs : List Point) :
    fan o first p xs = (edges first p xs).value + det o p - det o first ∧
    (edges first p xs).cost = xs.length+1 := by
  induction xs generalizing p with
  | nil => simp [fan,edges,tick,triangle,det]; ring
  | cons q qs ih =>
    obtain ⟨a,b⟩ := ih q
    simp only [fan,edges,tick,Measured.bind,Measured.map,a,b,List.length_cons]
    constructor
    · unfold triangle det; ring
    · omega

def shoelace : List Point → Measured Product ℤ
  | [] => .pure 0
  | p::xs => edges p p xs

theorem shoelace_spec (o p : Point) (xs : List Point) :
    (shoelace (p::xs)).value = fan o p p xs ∧
    (shoelace (p::xs)).cost = (p::xs).length := by
  obtain ⟨a,b⟩ := telescope o p p xs
  simp [shoelace,a,b]

end AlgorithmAnalysis.Taxicab
