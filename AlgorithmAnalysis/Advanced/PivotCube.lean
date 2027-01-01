module
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Triangular Klee–Minty dictionaries over the rationals. Index i
counts from one. The head is the newest (highest numbered) row.
Row i is xᵢ + slackᵢ = 5^i - 4 Fᵢ₋₁ and Fᵢ = 2 Fᵢ₋₁ + xᵢ.
A false bit sets xᵢ to zero, a true bit sets its slack to zero. -/

@[expose] public section
namespace AlgorithmAnalysis.PivotCube
abbrev Basis := List Bool

def lift (h : Bool) (k : ℕ) (u : ℚ) :=
  if h then 5^(k+1) - 2*u else 2*u

def value : Basis → ℚ
  | [] => 0
  | h::xs => lift h xs.length (value xs)

def width (xs : Basis) := 5^(xs.length+1) - 4*value xs

theorem box (xs : Basis) : 0 ≤ value xs ∧ value xs ≤ 5^xs.length := by
  induction xs with
  | nil => simp [value]
  | cons h xs ih =>
    have p : (0:ℚ) < 5^xs.length := by positivity
    cases h <;> simp only [value,lift,List.length_cons,pow_succ,Bool.false_eq_true,
      ite_false,ite_true] <;> constructor <;> linarith

theorem positive (xs : Basis) : 0 < width xs := by
  rw [width,pow_succ]
  linarith [(box xs).2, show (0:ℚ) < 5^xs.length by positivity]

def sign (b : Bool) : ℚ := if b then -1 else 1

/-- One available nonbasic variable, its objective coefficient and
step to the next basis. Every higher row keeps its basic variable. -/
inductive Edge : Basis → Basis → ℚ → ℚ → Prop
  | head (x : Bool) (l : Basis) : Edge (x::l) ((!x)::l) (sign x) (width l)
  | tail (x : Bool) {a b : Basis} {s r : ℚ} (e : Edge a b s r) :
      Edge (x::a) (x::b) (2*sign x*s) r

theorem moved {a b : Basis} {s r : ℚ} (e : Edge a b s r) :
    b.length = a.length ∧ 0 < r ∧ value b = value a + s*r := by
  induction e with
  | head x l =>
    refine ⟨rfl,positive _,?_⟩
    cases x <;> simp [value,lift,width,sign] <;> ring
  | tail x e ih =>
    refine ⟨by simp [ih.1],ih.2.1,?_⟩
    cases x <;> simp [value,lift,sign,ih.1,ih.2.2] <;> ring

/-- The displacement in the pivot row is the entering variable.
The remaining basic variables in all higher rows have strictly
positive slack throughout that displacement. -/
theorem segment {a b : Basis} {s r : ℚ} (e : Edge a b s r) (z : ℚ)
    (lo : 0 ≤ z) (hi : z ≤ r) :
    0 ≤ value a + s*z ∧ value a + s*z ≤ 5^a.length ∧
    0 < 5^(a.length+1) - 4*(value a+s*z) := by
  obtain ⟨eq,_,mv⟩ := moved e
  have p := box a
  have q := box b
  rw [mv,eq] at q
  have t : (0:ℚ) < 5^a.length := by positivity
  rw [pow_succ]
  rcases le_total s 0 with h|h <;> constructor
  · nlinarith
  · constructor <;> nlinarith
  · nlinarith
  · constructor <;> nlinarith

/-- false maximizes the objective, true maximizes its negative.
Inspect the lower rows first because every lower slope has magnitude
at least two after substitution into this row. -/
def pick (rev : Bool) : Basis → Option Basis
  | [] => none
  | x::l =>
    match pick (rev ^^ x) l with
    | some t => some (x::t)
    | none => if rev=x then some ((!x)::l) else none

def left (rev : Bool) : Basis → ℕ
  | [] => 0
  | x::l => left (rev ^^ x) l + if rev=x then 2^l.length else 0

theorem complement (l : Basis) : left false l + left true l + 1 = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;> simp [left,pow_succ] <;> omega

theorem transfer (a b : Bool) (s : ℚ) :
    sign a*(2*sign b*s) = 2*(sign (a ^^ b)*s) := by
  cases a <;> cases b <;> simp [sign]

theorem terminal (r : Bool) (l : Basis) (h : pick r l = none) :
    left r l = 0 ∧ ∀ b s t, Edge l b s t → sign r*s ≤ -1 := by
  induction l generalizing r with
  | nil => exact ⟨rfl,fun _ _ _ e => by cases e⟩
  | cons x l ih =>
    rw [pick] at h
    cases e : pick (r ^^ x) l with
    | some t => simp [e] at h
    | none =>
      have ne : r ≠ x := by simpa [e] using h
      obtain ⟨n,w⟩ := ih _ e
      refine ⟨by simp [left,n,ne],?_⟩
      intro b s t q
      cases q with
      | head => cases r <;> cases x <;> simp_all [sign]
      | tail _ f => rw [transfer]; linarith [w _ _ _ f]


theorem dantzig (r : Bool) (l u : Basis) (h : pick r l = some u) :
    left r l = left r u + 1 ∧ ∃ s t, Edge l u s t ∧ 1 ≤ sign r*s ∧
      ∀ b v w, Edge l b v w → sign r*v ≤ sign r*s := by
  induction l generalizing r u with
  | nil => simp [pick] at h
  | cons x l ih =>
    rw [pick] at h
    cases e : pick (r ^^ x) l with
    | some b =>
      simp only [e,Option.some.injEq] at h
      subst u
      obtain ⟨a,s,t,q,ge,max⟩ := ih _ _ e
      have m := (moved q).1
      refine ⟨by rw [left,left,m,a]; omega,_,_,.tail x q,?_,?_⟩
      · rw [transfer]; linarith
      · intro c v w edge
        rw [transfer]
        cases edge with
        | head =>
          have sm : sign r*sign x ≤ 1 := by cases r <;> cases x <;> simp [sign]
          linarith
        | tail _ f =>
          rw [transfer]
          linarith [max _ _ _ f]
    | none =>
      have z := terminal _ _ e
      have eq : r = x := by by_contra ne; simp [e,ne] at h
      subst x
      simp only [e,ite_true,Option.some.injEq] at h
      subst u
      have a : left false l = 0 := by simpa using z.1
      have p : sign r * sign r = 1 := by cases r <;> simp [sign]
      refine ⟨?_,_,_,.head r l,p.ge,?_⟩
      · have := complement l
        cases r <;> simp [left] <;> omega
      · intro c v w edge
        cases edge with
        | head => exact le_rfl
        | tail _ f =>
          rw [transfer,p]
          linarith [z.2 _ _ _ f]

theorem gain (l u : Basis) (h : pick false l = some u) :
    value l < value u ∧ u.length = l.length := by
  obtain ⟨_,s,t,e,g,_⟩ := dantzig _ _ _ h
  obtain ⟨a,b,c⟩ := moved e
  simp [sign] at g
  exact ⟨by nlinarith,a⟩

def trace : ℕ → Basis → List Basis
  | 0,l => [l]
  | b+1,l =>
    match pick false l with
    | none => [l]
    | some u => l::trace b u

theorem run (b : ℕ) (l : Basis) (fuel : left false l ≤ b) :
    (trace b l).length = left false l + 1 ∧
    (trace b l).Nodup ∧
    (∀ v ∈ trace b l, value l ≤ value v ∧ v.length = l.length) ∧
    ∃ v ∈ trace b l, pick false v = none := by
  induction b generalizing l with
  | zero =>
    have h : pick false l = none := by
      cases e : pick false l with
      | none => rfl
      | some u => have := (dantzig _ _ _ e).1; omega
    simp [trace,h,show left false l = 0 by omega]
  | succ b ih =>
    rw [trace]
    cases e : pick false l with
    | none => simp [e,(terminal _ _ e).1]
    | some u =>
      have a := (dantzig _ _ _ e).1
      obtain ⟨g,h⟩ := gain _ _ e
      obtain ⟨m,p,q,v,f,s⟩ := ih u (by omega)
      have ne : l ∉ trace b u := fun z => g.not_ge (q l z).1
      refine ⟨by simp [m,a],List.nodup_cons.mpr ⟨ne,p⟩,?_,v,List.mem_cons_of_mem _ f,s⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|z
      · exact ⟨le_rfl,rfl⟩
      · exact ⟨g.le.trans (q x z).1,(q x z).2.trans h⟩

def vertices (d : ℕ) := trace (2^d-1) (List.replicate d false)

theorem exponential (d : ℕ) :
    (vertices d).length = 2^d ∧ (vertices d).Nodup ∧
    (∀ v ∈ vertices d, v.length = d) ∧
    ∃ v ∈ vertices d, ∀ b s t, Edge v b s t → s ≤ -1 := by
  have eq : left false (List.replicate d false) + 1 = 2^d := by
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ,left,pow_succ]; omega
  obtain ⟨m,p,q,v,w,h⟩ := run (2^d-1) (List.replicate d false) (by omega)
  refine ⟨m.trans eq,p,fun b z => (q b z).2.trans List.length_replicate,v,w,?_⟩
  simpa [sign] using (terminal _ _ h).2

end AlgorithmAnalysis.PivotCube
