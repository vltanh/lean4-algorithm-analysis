module
public import AlgorithmAnalysis.Graphs.Forests.Disjoint
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Union by size with integer potentials

The offset on an arc is the value of the child minus the value of its
parent. The constraints within each component determine all differences,
and its representative can take any integer value.
-/
@[expose] public section
namespace AlgorithmAnalysis.Disjoint.Potential
open Measured
variable {V : Type}

structure Equation (V : Type) where
  x : V
  y : V
  delta : ℤ
  deriving Repr

def holds (e : Equation V) (p : V → ℤ) := p e.y - p e.x = e.delta
def models (es : List (Equation V)) (p : V → ℤ) := ∀ e ∈ es, holds e p

structure State (V : Type) where
  table : Table V
  offset : V → ℤ

variable [Fintype V] [DecidableEq V] {s : State V} {f : V → V} {v : V → ℤ}
  {P : (V → ℤ) → Prop}

/-- The solution space has a free translation at each representative. -/
structure Presents (s : State V) (f : V → V) (v : V → ℤ) (P : (V → ℤ) → Prop) : Prop where
  valid : Valid s.table f
  zero : ∀ i, v (f i) = 0
  step : ∀ i, s.offset i = v i - v (s.table.parent i)
  exact : ∀ p, P p ↔ ∀ i, p i = p (f i) + v i

def initial (V : Type) : State V := ⟨empty V,fun _ => 0⟩

theorem initial_spec (V : Type) [Fintype V] [DecidableEq V] :
    Presents (initial V) id (fun _ => 0) (fun _ => True) :=
  ⟨valid_empty _,fun _ => rfl,fun i => by simp [initial,empty],fun _ => by simp⟩

theorem Presents.shift (a : Presents s f v P) (c : V → ℤ) :
    P (fun i => c (f i) + v i) := by
  rw [a.exact]
  simp [a.valid.fixed,a.zero]

theorem Presents.realize (a : Presents s f v P) : P v := by
  rw [a.exact]
  simp [a.zero]

def climb (s : State V) : ℕ → V → Measured Read (V × ℤ)
  | 0,i => .pure (i,0)
  | j+1,i => (Measured.mk (s.table.parent i) 1).bind fun u =>
    if u=i then .pure (i,0) else (climb s j u).map fun (r,z) => (r,s.offset i + z)

theorem Presents.climb_spec (a : Presents s f v P) (i : V) (j : ℕ)
    (fuel : Fintype.card V < 2^j * s.table.size i) :
    (climb s j i).Ensures j (fun z => z=(f i,v i)) := by
  induction j generalizing i with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at fuel; exact (fuel.not_ge (a.valid.bounded i)).elim
  | succ j ih =>
    simp only [climb,Measured.bind,Ensures]
    split
    next e =>
      have r := (a.valid.root i).mp e
      have b := a.zero i
      rw [r] at b
      simp [Measured.pure,r,b]
    next ne =>
      obtain ⟨c,q⟩ := ih _ (a.valid.step _ _ ne fuel)
      simp only [Measured.map,q,a.valid.same,a.step]
      exact ⟨by omega,by simp⟩

def budget (V : Type) [Fintype V] := 1 + Nat.log 2 (Fintype.card V)
def lookup (s : State V) := climb s (budget V)

theorem Presents.lookup_spec (a : Presents s f v P) (i : V) :
    (lookup s i).Ensures (budget V) (fun z => z=(f i,v i)) :=
  a.climb_spec i _ (a.valid.fuel i)

def compare (s : State V) (x y : V) : Measured Read (Option ℤ) :=
  (lookup s x).bind fun (u,b) => (lookup s y).map fun (w,d) =>
    if u=w then some (d-b) else none

theorem Presents.compare_spec (a : Presents s f v P) (x y : V) :
    (compare s x y).Ensures (2*budget V) fun q =>
      ∀ d, (∃ p, P p ∧ p y - p x = d) ↔ q = none ∨ q = some d := by
  obtain ⟨c,u⟩ := a.lookup_spec x
  obtain ⟨b,w⟩ := a.lookup_spec y
  simp only [compare,Measured.bind,Measured.map,Ensures,u,w]
  refine ⟨by omega,fun d => ?_⟩
  by_cases h : f x = f y
  · simp only [h,↓reduceIte,reduceCtorEq,Option.some.injEq,false_or]
    constructor
    · rintro ⟨p,ok,z⟩
      rw [(a.exact p).mp ok y,(a.exact p).mp ok x,h] at z
      omega
    · exact fun z => ⟨v,a.realize,z⟩
  · simp only [ite_eq_right h,true_or]
    refine ⟨fun _ => trivial,fun _ => ⟨_,a.shift (fun i => if i=f y then d + v x - v y else 0),?_⟩⟩
    simp [h]

def linkTo (s : State V) (u w : V) (z : ℤ) : State V :=
  ⟨link s.table u w,Function.update s.offset u z⟩

def adjust (f : V → V) (v : V → ℤ) (u : V) (z : ℤ) (i : V) :=
  if f i = u then v i + z else v i

theorem Presents.link_spec (a : Presents s f v P) {u w : V} (z : ℤ)
    (hu : f u = u) (hw : f w = w) (ne : u ≠ w) (le : s.table.size u ≤ s.table.size w) :
    Presents (linkTo s u w z) (relabel f u w) (adjust f v u z)
      (fun p => P p ∧ p u = p w + z) := by
  have zu : v u = 0 := by simpa [hu] using a.zero u
  have zw : v w = 0 := by simpa [hw] using a.zero w
  refine ⟨a.valid.link_valid hu hw ne le,?_,?_,?_⟩
  · intro i
    rw [relabel]
    split
    · simp [adjust,hw,Ne.symm ne,zw]
    next h => simp [adjust,a.valid.fixed,h,a.zero]
  · intro i
    by_cases e : i=u
    · subst i
      simp [linkTo,link,adjust,hu,hw,Ne.symm ne,zu,zw]
    · simp only [linkTo,link,Function.update_of_ne e,a.step,adjust,a.valid.same]
      split <;> omega
  · intro p
    rw [a.exact]
    constructor
    · rintro ⟨q,r⟩ i
      have b := q i
      unfold relabel adjust
      split
      next h => rw [h] at b; omega
      · exact b
    · intro q
      have r := q u
      simp [relabel,adjust,hu,zu] at r
      refine ⟨fun i => ?_,r⟩
      have b := q i
      unfold relabel adjust at b
      split at b
      next h => rw [h]; omega
      · exact b

theorem Presents.congr (a : Presents s f v P) {Q : (V → ℤ) → Prop} (e : ∀ p, P p ↔ Q p) :
    Presents s f v Q :=
  ⟨a.valid,a.zero,a.step,fun p => (e p).symm.trans (a.exact p)⟩

def impose (s : State V) (e : Equation V) : Measured Read (Option (State V)) :=
  (lookup s e.x).bind fun (u,b) => (lookup s e.y).map fun (w,d) =>
    let z := d-b-e.delta
    if u=w then (if z=0 then some s else none)
    else if s.table.size u ≤ s.table.size w then some (linkTo s u w z)
    else some (linkTo s w u (-z))

def Result (P : (V → ℤ) → Prop) : Option (State V) → Prop
  | none => ∀ p, ¬P p
  | some s => ∃ f v, Presents s f v P

theorem Presents.impose_spec (a : Presents s f v P) (e : Equation V) :
    (impose s e).Ensures (2*budget V) (Result (fun p => P p ∧ holds e p)) := by
  obtain ⟨c,u⟩ := a.lookup_spec e.x
  obtain ⟨b,w⟩ := a.lookup_spec e.y
  simp only [impose,Measured.bind,Measured.map,Ensures,u,w]
  refine ⟨by omega,?_⟩
  have calcEq (p : V → ℤ) (ok : P p) :
      p e.y - p e.x = (p (f e.y) + v e.y) - (p (f e.x) + v e.x) := by
    rw [← (a.exact p).mp ok e.y,← (a.exact p).mp ok e.x]
  split
  next same =>
    split
    next yes =>
      refine ⟨_,_,a.congr (fun p => (and_iff_left_of_imp ?_).symm)⟩
      intro h
      rw [holds,calcEq p h,same]
      omega
    next no =>
      rintro p ⟨q,z⟩
      rw [holds,calcEq p q,same] at z
      omega
  next ne =>
    split
    next le =>
      refine ⟨_,_,(a.link_spec _ (a.valid.fixed _) (a.valid.fixed _) ne le).congr ?_⟩
      intro p
      apply and_congr_right
      intro h
      rw [holds,calcEq p h]
      omega
    next gt =>
      refine ⟨_,_,(a.link_spec _ (a.valid.fixed _) (a.valid.fixed _)
        (Ne.symm ne) (le_of_not_ge gt)).congr ?_⟩
      intro p
      apply and_congr_right
      intro h
      rw [holds,calcEq p h]
      omega

def run : List (Equation V) → State V → Measured Read (Option (State V))
  | [],s => .pure (some s)
  | e::es,s => (impose s e).bind fun
    | none => .pure none
    | some t => run es t

theorem Presents.run_spec (a : Presents s f v P) (es : List (Equation V)) :
    (run es s).Ensures (es.length*(2*budget V)) (Result (fun p => P p ∧ models es p)) := by
  induction es generalizing s f v P with
  | nil => exact ⟨Nat.zero_le _,_,_,a.congr (by simp [models])⟩
  | cons e es ih =>
    rw [run,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (a.impose_spec e).bind
    intro t h
    cases t with
    | none =>
      refine ⟨Nat.zero_le _,?_⟩
      rintro p ⟨hp,m⟩
      exact h p ⟨hp,m _ List.mem_cons_self⟩
    | some t =>
      obtain ⟨g,u,b⟩ := h
      have d : (fun p => P p ∧ models (e::es) p) =
          (fun p => (P p ∧ holds e p) ∧ models es p) := by
        funext p
        simp [models,and_assoc]
      rw [d]
      exact ih b

def solve (es : List (Equation V)) := run es (initial V)

theorem solve_spec (es : List (Equation V)) :
    (solve es).Ensures (es.length*(2*budget V)) (Result (models es)) := by
  have h := (initial_spec V).run_spec es
  simpa [solve] using h

theorem feasible (es : List (Equation V)) :
    (solve es).value ≠ none ↔ ∃ p, models es p := by
  have h := (solve_spec es).2
  cases z : (solve es).value with
  | none =>
    rw [z] at h
    exact iff_of_false (fun q => q rfl) (fun ⟨p,hp⟩ => h p hp)
  | some s =>
    rw [z] at h
    obtain ⟨f,v,a⟩ := h
    exact iff_of_true (by simp) ⟨v,a.realize⟩

end AlgorithmAnalysis.Disjoint.Potential
