module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.MinMax

/-!
# Largest rectangle under a histogram

A decreasing stack groups consecutive prefix lengths with the same minimum.
Extending on the left merges the groups at least as tall as the new bar.
A surviving group can extend one step farther. Only groups removed from
the stack need their areas recorded before the extension.
-/

@[expose] public section
namespace AlgorithmAnalysis.Histogram
open Measured

/-- A rectangle occupies a contiguous block and fits beneath every bar there. -/
def Rectangle (xs : List ℕ) (n : ℕ) :=
  ∃ l b r : List ℕ, ∃ h, xs = l ++ (b ++ r) ∧ (∀ x ∈ b, h ≤ x) ∧ b.length * h = n

def Upper (xs : List ℕ) (b : ℕ) := ∀ n, Rectangle xs n → n ≤ b

def span (h : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => if h ≤ x then span h xs + 1 else 0

theorem span_witness (h : ℕ) (xs : List ℕ) :
    ∃ b r : List ℕ, xs = b ++ r ∧ (∀ x ∈ b, h ≤ x) ∧ b.length = span h xs := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,rfl⟩
  | cons x xs ih =>
    rw [span]
    split
    next le =>
      obtain ⟨b,r,rfl,bound,len⟩ := ih
      exact ⟨x::b,r,rfl,by simp [le]; exact bound,by simp [len]⟩
    · exact ⟨[],_,rfl,by simp,rfl⟩

theorem le_span (h : ℕ) (b r : List ℕ) (high : ∀ x ∈ b, h ≤ x) :
    b.length ≤ span h (b ++ r) := by
  induction b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.cons_append,span,ite_eq_left (high x (.head _))]
    exact Nat.succ_le_succ (ih fun y m => high y (.tail _ m))

theorem upper_cons (x : ℕ) (xs : List ℕ) (u : ℕ) :
    Upper (x::xs) u ↔ Upper xs u ∧ ∀ h, span h (x::xs) * h ≤ u := by
  constructor
  · intro a
    constructor
    · rintro n ⟨l,b,r,h,rfl,bound,w⟩
      exact a n ⟨x::l,b,r,h,rfl,bound,w⟩
    · intro h
      obtain ⟨b,r,e,bound,w⟩ := span_witness h (x::xs)
      exact a _ ⟨[],b,r,h,e,bound,by rw [w]⟩
  · rintro ⟨a,head⟩ n ⟨l,b,r,h,e,bound,rfl⟩
    cases l with
    | nil =>
      rw [List.nil_append] at e
      have := head h
      rw [e] at this
      exact (Nat.mul_le_mul_right _ (le_span h b r bound)).trans this
    | cons y l =>
      exact a _ ⟨l,b,r,h,(List.cons.inj e).2,bound,rfl⟩

structure Group where
  height : ℕ
  width : ℕ

abbrev Stack := List Group

def Ordered (s : Stack) := s.Pairwise fun a b => b.height < a.height

def cover (h : ℕ) : Stack → ℕ
  | [] => 0
  | p::s => if h ≤ p.height then p.width + cover h s else 0

def area (k : ℕ) : Stack → ℕ
  | [] => 0
  | p::s => max ((k+p.width)*p.height) (area (k+p.width) s)

theorem area_mono (s : Stack) {i j : ℕ} (le : i ≤ j) : area i s ≤ area j s := by
  induction s generalizing i j with
  | nil => exact le_rfl
  | cons p s ih =>
    have b := Nat.add_le_add_right le p.width
    exact max_le_max (Nat.mul_le_mul_right _ b) (ih b)

theorem cover_le (s : Stack) (h k : ℕ) :
    (k + cover h s) * h ≤ max (k*h) (area k s) := by
  induction s generalizing k with
  | nil => exact le_max_left _ _
  | cons p s ih =>
    rw [cover,area]
    split
    next le =>
      rw [← Nat.add_assoc]
      exact (ih _).trans ((max_le_max (Nat.mul_le_mul_left _ le) le_rfl).trans (le_max_right _ _))
    · exact le_max_left _ _

theorem area_le {s : Stack} (o : Ordered s) (k u : ℕ)
    (bound : ∀ p ∈ s, (k+cover p.height s)*p.height ≤ u) : area k s ≤ u := by
  induction s generalizing k with
  | nil => exact Nat.zero_le _
  | cons p s ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    rw [area,max_le_iff]
    constructor
    · have b := bound p (.head _)
      rw [cover,ite_eq_left le_rfl] at b
      exact (Nat.mul_le_mul_right _ (by omega : k+p.width ≤ k+(p.width+cover p.height s))).trans b
    · apply ih tail
      intro q m
      have b := bound q (.tail _ m)
      rw [cover,ite_eq_left (first q m).le,← Nat.add_assoc] at b
      exact b

structure Profile (s : Stack) (xs : List ℕ) : Prop where
  order : Ordered s
  spans : ∀ h, cover h s = span h xs

theorem Profile.area_iff {s : Stack} {xs : List ℕ} (p : Profile s xs) (u : ℕ) :
    area 0 s ≤ u ↔ ∀ h, span h xs * h ≤ u := by
  constructor
  · intro b h
    have w := cover_le s h 0
    simp only [Nat.zero_add,Nat.zero_mul,Nat.zero_max,p.spans] at w
    exact w.trans b
  · intro b
    exact area_le p.order _ _ fun z _ => by rw [Nat.zero_add,p.spans]; exact b _

inductive Move | push | pop

def add (x k : ℕ) : Stack → Measured Move (Stack × ℕ)
  | [] => tick Move ([⟨x,k+1⟩],0)
  | p::s =>
    if p.height < x then tick Move (⟨x,k+1⟩::p::s,0)
    else
      (add x (k+p.width) s).bind fun z =>
      tick Move (z.1,max ((k+p.width)*p.height) z.2)

structure Added (x k : ℕ) (s : Stack) (z : Measured Move (Stack × ℕ)) : Prop where
  order : Ordered z.value.1
  spans : ∀ h, cover h z.value.1 = if h ≤ x then k+1+cover h s else 0
  score : max z.value.2 (area 0 z.value.1) = max (area k s) (area 0 z.value.1)
  cost : z.cost + z.value.1.length = s.length + 2

theorem add_spec (x k : ℕ) {s : Stack} (o : Ordered s) : Added x k s (add x k s) := by
  induction s generalizing k with
  | nil => exact ⟨List.pairwise_singleton _ _,fun _ => rfl,rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
    rw [add]
    split
    next low =>
      have above : ∀ q ∈ p::s, q.height < x := by
        intro q m
        rcases List.mem_cons.mp m with rfl|m
        · exact low
        · exact (first q m).trans low
      have mono := area_mono (p::s) (Nat.le_succ k)
      refine ⟨List.pairwise_cons.mpr ⟨above,o⟩,fun _ => rfl,?_,?_⟩
      · simp only [tick,area.eq_2 0,Nat.zero_add]
        rw [Nat.zero_max,max_eq_right (mono.trans (le_max_right _ _))]
      · simp only [tick,List.length_cons]; omega
    next high =>
      obtain ⟨ord,spans,score,cost⟩ := ih (k+p.width) tail
      simp only [Measured.bind,tick]
      refine ⟨ord,fun h => ?_,?_,?_⟩
      · rw [spans]
        split
        next le =>
          rw [cover,ite_eq_left (by omega)]
          omega
        · rfl
      · rw [area,max_assoc,score,← max_assoc]
      · simp only [List.length_cons]
        omega


def build : List ℕ → Measured Move (Stack × ℕ)
  | [] => .pure ([],0)
  | x::xs =>
    (build xs).bind fun t =>
    (add x 0 t.1).map fun u => (u.1,max u.2 t.2)

theorem build_spec (xs : List ℕ) :
    let z := build xs
    Profile z.value.1 xs ∧
    (∀ u, max z.value.2 (area 0 z.value.1) ≤ u ↔ Upper xs u) ∧
    z.cost + z.value.1.length = 2*xs.length := by
  induction xs with
  | nil =>
    refine ⟨⟨List.Pairwise.nil,fun _ => rfl⟩,fun u => ⟨?_,fun _ => Nat.zero_le _⟩,rfl⟩
    rintro _ n ⟨l,b,r,h,eq,_,rfl⟩
    have := congrArg List.length eq
    simp only [List.length_nil,List.length_append] at this
    rw [show b.length=0 by omega,Nat.zero_mul]
    exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨profile,all,cost⟩ := ih
    obtain ⟨ord,spans,score,c⟩ := add_spec x 0 profile.order
    have p : Profile (add x 0 (build xs).value.1).value.1 (x::xs) := by
      refine ⟨ord,fun h => ?_⟩
      rw [spans,span,profile.spans,Nat.add_comm 1]
    simp only [build,Measured.bind,Measured.map,List.length_cons]
    refine ⟨p,fun u => ?_,by omega⟩
    rw [upper_cons,← all,← p.area_iff,max_comm _ (build xs).value.2,max_assoc,
      score,← max_assoc,max_le_iff]

def drain (k : ℕ) : Stack → Measured Move ℕ
  | [] => .pure 0
  | p::s =>
    (drain (k+p.width) s).bind fun a =>
    tick Move (max ((k+p.width)*p.height) a)

theorem drain_spec (k : ℕ) (s : Stack) :
    (drain k s).value = area k s ∧ (drain k s).cost = s.length := by
  induction s generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨e,c⟩ := ih (k+p.width)
    simp [drain,Measured.bind,tick,e,c,area]

def largest (xs : List ℕ) :=
  (build xs).bind fun z => (drain 0 z.1).map (max z.2)

theorem largest_iff (xs : List ℕ) (u : ℕ) : (largest xs).value ≤ u ↔ Upper xs u := by
  simp only [largest,Measured.bind,Measured.map,(drain_spec _ _).1]
  exact (build_spec xs).2.1 u

theorem largest_spec (xs : List ℕ) :
    let z := largest xs
    Rectangle xs z.value ∧ Upper xs z.value ∧ z.cost = 2*xs.length := by
  have bound := (largest_iff xs _).mp le_rfl
  refine ⟨?_,bound,?_⟩
  · by_cases e : (largest xs).value = 0
    · exact ⟨[],[],xs,0,rfl,by simp,e.symm⟩
    by_contra missing
    have smaller : Upper xs ((largest xs).value-1) := by
      intro n r
      have ne : n ≠ (largest xs).value := fun eq => missing (eq ▸ r)
      have := bound n r
      omega
    have := (largest_iff xs _).mpr smaller
    omega
  · simp only [largest,Measured.bind,Measured.map,(drain_spec _ _).2]
    exact (build_spec xs).2.2

end AlgorithmAnalysis.Histogram
