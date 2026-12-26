module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Choose

@[expose] public section
/-! Signed all-pairs closure. An improving loop is starred at the pivot.
Both infinities are semantic values, never integer sentinels. -/
namespace AlgorithmAnalysis
namespace Closure
inductive Cost
  | inf | val (z : ℤ) | neg
  deriving Repr, DecidableEq, Inhabited
open Cost
def better : Cost → Cost → Cost
  | inf, b => b
  | a, inf => a
  | val a, val b => val (min a b)
  | _, _ => neg
def add : Cost → Cost → Cost
  | inf, _ | _, inf => inf
  | val a, val b => val (a+b)
  | _, _ => neg
def le : Cost → ℤ → Prop
  | inf, _ => False
  | neg, _ => True
  | val a, z => a ≤ z
def discount : Cost → Bool
  | inf => false
  | neg => true
  | val z => z < 0
theorem mono {a : Cost} {z w : ℤ} (h : le a z) (e : z ≤ w) : le a w := by
  cases a <;> simp_all [le]; omega
@[simp] theorem better_iff (a b : Cost) (z : ℤ) :
    le (better a b) z ↔ le a z ∨ le b z := by
  cases a <;> cases b <;> simp [le,better]
theorem add_iff (a b : Cost) (z : ℤ) :
    le (add a b) z ↔ ∃ i j, le a i ∧ le b j ∧ i+j ≤ z := by
  cases a <;> cases b <;> simp [le,add]
  · rename_i a b
    exact ⟨fun h => ⟨a,le_rfl,b,le_rfl,h⟩,by rintro ⟨_,_,_,_,_⟩; omega⟩
  · rename_i a
    exact ⟨a,le_rfl,z-a,by omega⟩
  · rename_i b
    exact ⟨z-b,b,le_rfl,by omega⟩
  · exact ⟨z,0,by omega⟩
def via (a c b : Cost) := add (add a (if discount c then neg else val 0)) b
theorem via_iff (a c b : Cost) (z : ℤ) :
    le (via a c b) z ↔ ∃ i j, le a i ∧ le b j ∧ (i+j ≤ z ∨ le c (-1)) := by
  have e (t : ℤ) : le (if discount c then neg else val 0) t ↔ 0 ≤ t ∨ le c (-1) := by
    cases c with
    | inf | neg => simp [discount,le]
    | val a =>
      by_cases h : a < 0 <;> simp [discount,h,le] <;> omega
  simp only [via,add_iff,e]
  constructor
  · rintro ⟨l,j,⟨i,t,hi,hc,ht⟩,hj,h⟩
    exact ⟨i,j,hi,hj,by rcases hc with r|r; exact .inl (by omega); exact .inr r⟩
  · rintro ⟨i,j,hi,hj,h⟩
    exact ⟨z-j,j,⟨i,z-j-i,hi,by rcases h with r|r; exact .inl (by omega); exact .inr r,
      by omega⟩,hj,by omega⟩

variable {n : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → Cost
abbrev Input (n : ℕ) := Fin n → Fin n → Option ℤ
def init (g : Input n) : Matrix n := cache fun x => cache fun y =>
  better (if x = y then val 0 else inf) ((g x y).elim inf val)
def step (d : Matrix n) (p : Fin n) : Matrix n := cache fun x => cache fun y =>
  better (d x y) (via (d x p) (d p p) (d p y))
abbrev Table (n : ℕ) := Vector (Vector Cost n) n
def read (d : Table n) : Matrix n := fun i j => (d[i]'i.isLt)[j]'j.isLt
def build (d : Matrix n) : Table n := Vector.ofFn fun i => Vector.ofFn (d i)
@[simp] theorem read_build (d : Matrix n) : read (build d) = d := by
  funext x y; simp [read,build]
def pivot (d : Table n) (k : Fin n) : Table n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    better d[i][j] (via d[i][k] d[k][k] d[k][j])
theorem pivot_read (d : Table n) (k : Fin n) : read (pivot d k) = step (read d) k := by
  funext i j; simp [step,read,pivot]
def table (g : Input n) := (List.finRange n).foldl pivot (build (init g))
@[macro_inline] def floyd (g : Input n) := read (table g)
theorem table_eq (g : Input n) : floyd g = (List.finRange n).foldl step (init g) := by
  have aux (l : List (Fin n)) (d : Table n) :
      read (l.foldl pivot d) = l.foldl step (read d) := by
    induction l generalizing d with
    | nil => rfl
    | cons k l ih => rw [List.foldl_cons,ih,pivot_read,List.foldl_cons]
  exact (aux _ _).trans (by rw [read_build])

variable {d : Matrix n} {p q x y : Fin n} {z : ℤ}
theorem splitStep : le (step d p x y) z ↔ le (d x y) z ∨
    ∃ i j, le (d x p) i ∧ le (d p y) j ∧ (i+j ≤ z ∨ le (d p p) (-1)) := by
  simp [step,via_iff]
def Closed (d : Matrix n) (p : Fin n) :=
  ∀ x y i j, le (d x p) i → le (d p y) j → le (d x y) (i+j)

theorem closed_new (d : Matrix n) (p : Fin n) : Closed (step d p) p := by
  intro x y a b u v
  apply splitStep.mpr
  right
  have left : ∃ i, le (d x p) i ∧ (i ≤ a ∨ le (d p p) (-1)) := by
    rcases splitStep.mp u with h|⟨i,j,s,t,r⟩
    · exact ⟨_,h,.inl le_rfl⟩
    · exact ⟨i,s,or_iff_not_imp_left.mpr fun m => r.elim (fun _ => mono t (by omega)) id⟩
  have right : ∃ j, le (d p y) j ∧ (j ≤ b ∨ le (d p p) (-1)) := by
    rcases splitStep.mp v with h|⟨i,j,s,t,r⟩
    · exact ⟨_,h,.inl le_rfl⟩
    · exact ⟨j,t,or_iff_not_imp_left.mpr fun m => r.elim (fun _ => mono s (by omega)) id⟩
  obtain ⟨i,s,h⟩ := left
  obtain ⟨j,t,k⟩ := right
  exact ⟨i,j,s,t,or_iff_not_imp_right.mpr fun m => add_le_add (h.resolve_right m) (k.resolve_right m)⟩

theorem closed_old (C : Closed d q) (p : Fin n) : Closed (step d p) q := by
  intro x y a b u v
  apply splitStep.mpr
  rcases splitStep.mp u with e|⟨i,j,s,t,h⟩ <;> rcases splitStep.mp v with f|⟨l,r,w,o,k⟩
  · exact .inl (C _ _ _ _ e f)
  · exact .inr ⟨a+l,r,C _ _ _ _ e w,o,k.imp_left (by omega)⟩
  · exact .inr ⟨i,j+b,s,C _ _ _ _ t f,h.imp_left (by omega)⟩
  · refine .inr ⟨i,r,s,o,or_iff_not_imp_right.mpr fun m => ?_⟩
    have := h.resolve_right m
    have := k.resolve_right m
    have mid : 0 ≤ j+l := by
      by_contra e
      exact m (mono (C _ _ _ _ t w) (by omega))
    omega

inductive Walk (g : Input n) : Fin n → Fin n → ℤ → Prop
  | nil (x : Fin n) : Walk g x x 0
  | arc {x y : Fin n} {w : ℤ} (e : g x y = some w) : Walk g x y w
  | join {x p y : Fin n} {a b : ℤ} (u : Walk g x p a) (v : Walk g p y b) : Walk g x y (a+b)

variable {g : Input n}
def Attains (g : Input n) (d : Matrix n) :=
  ∀ x y z, le (d x y) z → ∃ w ≤ z, Walk g x y w

theorem repeat_loop {a b c : ℤ} (u : Walk g x p a) (v : Walk g p y b)
    (w : Walk g p p c) (h : c ≤ -1) (k : ℕ) :
    ∃ l ≤ a+b-(k:ℤ), Walk g x y l := by
  induction k generalizing a with
  | zero => exact ⟨_,by simp,u.join v⟩
  | succ k ih =>
    obtain ⟨l,t,r⟩ := ih (u.join w)
    exact ⟨l,by omega,r⟩

theorem attained_step (A : Attains g d) (p : Fin n) : Attains g (step d p) := by
  intro x y z t
  rcases splitStep.mp t with e|⟨i,j,s,r,h⟩
  · exact A _ _ _ e
  obtain ⟨a,l,u⟩ := A _ _ _ s
  obtain ⟨b,o,v⟩ := A _ _ _ r
  rcases h with h|h
  · exact ⟨a+b,by omega,u.join v⟩
  obtain ⟨c,m,w⟩ := A _ _ _ h
  obtain ⟨j,r,t⟩ := repeat_loop u v w m (a+b-z).toNat
  exact ⟨j,by omega,t⟩

theorem fold_spec (l : List (Fin n)) (A : Attains g d) :
    Attains g (l.foldl step d) ∧
    (∀ q, q ∈ l ∨ Closed d q → Closed (l.foldl step d) q) ∧
    ∀ x y z, le (d x y) z → le (l.foldl step d x y) z := by
  induction l generalizing d with
  | nil => exact ⟨A,fun q r => r.resolve_left (by simp),fun _ _ _ h => h⟩
  | cons p l ih =>
    obtain ⟨a,b,c⟩ := ih (attained_step A p)
    refine ⟨a,?_,fun x y z h => c _ _ _ (splitStep.mpr (.inl h))⟩
    intro q h
    apply b
    rcases h with e|e
    · rcases List.mem_cons.mp e with rfl|r
      · exact .inr (closed_new _ _)
      · exact .inl r
    · exact .inr (closed_old e _)

/-- This also settles pairs downstream of a negative cycle and pairs
unaffected by a negative cycle elsewhere in the graph. -/
theorem verified (g : Input n) (x y : Fin n) (z : ℤ) :
    le (floyd g x y) z ↔ ∃ w ≤ z, Walk g x y w := by
  rw [table_eq]
  have initial : Attains g (init g) := by
    intro i j k h
    simp only [init,cache_at,better_iff] at h
    rcases h with a|a
    · split at a
      next e => subst j; exact ⟨0,a,.nil i⟩
      next => contradiction
    · cases b : g i j with
      | none => rw [b] at a; contradiction
      | some w => rw [b] at a; exact ⟨w,a,.arc b⟩
  obtain ⟨a,b,c⟩ := fold_spec (List.finRange n) initial
  refine ⟨a _ _ _,?_⟩
  rintro ⟨w,h,t⟩
  apply mono _ h
  clear h
  induction t with
  | nil i => apply c; simp only [init,cache_at,better_iff,ite_true]; exact .inl le_rfl
  | arc e => apply c; simp only [init,cache_at,better_iff,e]; exact .inr le_rfl
  | @join i p j l r _ _ il ir =>
    exact b p (.inl (List.mem_finRange p)) i j _ _ il ir
inductive Update | pivotCell

/-- The functional closure counts one cell update per source, target and pivot.
Initialization and lookup of the completed table are outside this unit. -/
def measuredFloyd (g : Input n) :=
  Measured.fold (fun d p => Measured.matrix Update (fun x y =>
    better (d x y) (via (d x p) (d p p) (d p y)))) (init g) (List.finRange n)

theorem measuredFloyd_exact (g : Input n) :
    measuredFloyd g = ⟨floyd g, n^3⟩ := by
  unfold measuredFloyd
  rw [Measured.fold_exact _ step (fun _ => n*n) (fun d p => Measured.matrix_exact Update _)]
  rw [table_eq, List.map_const', List.sum_replicate_nat, List.length_finRange]
  simp [pow_succ, Nat.mul_assoc]

end Closure
end AlgorithmAnalysis
