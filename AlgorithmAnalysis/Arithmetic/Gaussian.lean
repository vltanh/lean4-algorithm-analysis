module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Gaussian elimination and parametrized back substitution

A rectangular system may have free columns. Store one optional pivot row
per column. The assignments to the free columns parametrize the solution
set bijectively. Every elimination step materializes the trailing augmented
matrix, including zero rows.
-/

@[expose] public section
namespace AlgorithmAnalysis.Gaussian
open Finset Measured
variable {K : Type} [Field K] {n : ℕ}

structure Row (K : Type) (n : ℕ) where
  a : Fin n → K
  b : K

abbrev System (K : Type) (n : ℕ) := List (Row K n)
abbrev Values (K : Type) (n : ℕ) := Fin n → K

def Solves (rows : System K n) (x : Values K n) : Prop :=
  ∀ r ∈ rows, ∑ i, r.a i * x i = r.b

/-- Back substitution in the first row with the remaining coordinates known. -/
def first (p : Row K (n+1)) (x : Values K n) :=
  (p.b - ∑ i, p.a i.succ * x i) / p.a 0

def Forces (p : Option (Row K (n+1))) (x : Values K (n+1)) : Prop :=
  match p with
  | none => True
  | some r => x 0 = first r (Fin.tail x)

theorem pivot_iff (p : Row K (n+1)) (hp : p.a 0 ≠ 0) (x : Values K (n+1)) :
    Forces (some p) x ↔ ∑ i, p.a i * x i = p.b := by
  simp only [Forces, first, eq_div_iff hp, eq_sub_iff_add_eq, Fin.sum_univ_succ,
    Fin.tail, mul_comm (x 0)]

inductive Cell | write

def shorten (p : Option (Row K (n+1))) (r : Row K (n+1)) : Measured Cell (Row K n) :=
  let (a,b) := match p with
    | none => (fun i : Fin n => r.a i.succ, r.b)
    | some q =>
      let c := r.a 0 / q.a 0
      (fun i : Fin n => r.a i.succ - c * q.a i.succ, r.b - c * q.b)
  (materialize Cell a).bind fun v => tick Cell (⟨v,b⟩ : Row K n)

@[simp] theorem shorten_cost (p : Option (Row K (n+1))) (r : Row K (n+1)) :
    (shorten p r).cost = n+1 := by
  cases p <;> simp [shorten, materialize_exact, Measured.bind]

theorem eliminate_row (p r : Row K (n+1)) (hp : p.a 0 ≠ 0) (x : Values K (n+1))
    (h : ∑ i, p.a i * x i = p.b) :
    let s := (shorten (some p) r).value
    (∑ i, s.a i * Fin.tail x i = s.b) ↔ ∑ i, r.a i * x i = r.b := by
  let c := r.a 0 / p.a 0
  have key : c * p.a 0 = r.a 0 := div_mul_cancel₀ _ hp
  rw [Fin.sum_univ_succ] at h
  simp only [shorten, materialize_exact, Measured.bind, tick_value, cache_at, Fin.tail,
    sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, Fin.sum_univ_succ]
  rw [← h, mul_add, ← mul_assoc, key]
  constructor <;> intro eq
  · calc
      _ = r.a 0 * x 0 +
          ((∑ i : Fin n, r.a i.succ * x i.succ) - c * ∑ i : Fin n, p.a i.succ * x i.succ)
          + c * ∑ i : Fin n, p.a i.succ * x i.succ := by ring
      _ = _ := by rw [eq]; ring
  · rw [← eq]
    ring

section
variable [DecidableEq K]

def pivot (rows : System K (n+1)) := rows.find? fun r => decide (r.a 0 ≠ 0)

def smaller (rows : System K (n+1)) := rows.map fun r => (shorten (pivot rows) r).value

theorem reduce_iff (rows : System K (n+1)) (x : Values K (n+1)) :
    Solves rows x ↔ Forces (pivot rows) x ∧ Solves (smaller rows) (Fin.tail x) := by
  unfold smaller
  cases h : pivot rows with
  | none =>
    have z : ∀ r ∈ rows, r.a 0 = 0 := by
      simpa [pivot, List.find?_eq_none] using h
    simp only [Solves, Forces, true_and, List.forall_mem_map]
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    simp [shorten, materialize_exact, Measured.bind, Fin.tail, Fin.sum_univ_succ, z r hr]
  | some p =>
    change rows.find? (fun r => decide (r.a 0 ≠ 0)) = some p at h
    have pm := List.mem_of_find?_eq_some h
    have pn : p.a 0 ≠ 0 := by simpa using List.find?_some h
    simp only [Solves, List.forall_mem_map, pivot_iff _ pn]
    exact ⟨fun hs => ⟨hs p pm, fun r hr => (eliminate_row p r pn x (hs p pm)).mpr (hs r hr)⟩,
      fun ⟨hp, hs⟩ r hr => (eliminate_row p r pn x hp).mp (hs r hr)⟩

inductive Family (K : Type) : ℕ → Type
  | empty : Family K 0
  | push {n : ℕ} (pivot : Option (Row K (n+1))) (rest : Family K n) : Family K (n+1)

def Family.Holds : {n : ℕ} → Family K n → Values K n → Prop
  | 0, .empty, _ => True
  | _+1, .push p f, x => Forces p x ∧ f.Holds (Fin.tail x)

def eliminate : {n : ℕ} → System K n → Measured Cell (Option (Family K n))
  | 0, rows => .pure (if rows.all (fun r => decide (r.b = 0)) then some .empty else none)
  | _+1, rows =>
    let p := pivot rows
    (batch (shorten p) rows).bind fun rs =>
      (eliminate rs).map (Option.map (Family.push p))

def Accepts (out : Option (Family K n)) (x : Values K n) : Prop :=
  match out with
  | none => False
  | some f => f.Holds x

theorem eliminate_spec (rows : System K n) (x : Values K n) :
    Solves rows x ↔ Accepts (eliminate rows).value x := by
  induction n with
  | zero =>
    simp only [Solves, eliminate, Measured.pure, List.all_eq_true, decide_eq_true_eq,
      Finset.univ_eq_empty, sum_empty]
    split <;> simp_all [Accepts, Family.Holds, eq_comm (a := (0 : K))]
  | succ n ih =>
    rw [reduce_iff, ih]
    simp only [eliminate, Measured.bind, Measured.map, (batch_exact _ _).1, smaller]
    cases (eliminate (rows.map fun r => (shorten (pivot rows) r).value)).value <;> simp [Accepts, Family.Holds]

theorem eliminate_cost (rows : System K n) :
    (eliminate rows).cost = rows.length * (n * (n+1) / 2) := by
  induction n with
  | zero => simp [eliminate, Measured.pure]
  | succ n ih =>
    have e : (n+1)*(n+1+1)/2 = n*(n+1)/2 + (n+1) := by
      rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring, Nat.add_mul_div_left _ _ (by decide)]
    simp only [eliminate, Measured.bind, Measured.map, (batch_exact _ _).1, (batch_exact _ _).2,
      shorten_cost, ih, List.length_map, e, Nat.mul_add rows.length]
    simp [Nat.add_comm, Nat.mul_add]

end

namespace Family

def free : {n : ℕ} → Family K n → Fin n → Bool
  | 0, .empty => Fin.elim0
  | _+1, .push p f => Fin.cons p.isNone f.free

inductive Product | term

def assign : {n : ℕ} → Family K n → Values K n → Measured Product (Values K n)
  | 0, .empty, _ => .pure Fin.elim0
  | n+1, .push p f, u =>
    (assign f (Fin.tail u)).bind fun y =>
      match p with
      | none => .pure (cache (Fin.cons (u 0) y))
      | some r => ⟨cache (Fin.cons (first r y) y), n⟩

omit [Field K] in
theorem cons_iff (a : K) (y : Values K n) (x : Values K (n+1)) :
    cache (Fin.cons a y) = x ↔ x 0 = a ∧ y = Fin.tail x := by
  have h : cache (Fin.cons a y) = Fin.cons a y := funext fun _ => cache_at _ _
  rw [h]
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    exact Fin.cons_self_tail _

theorem assign_spec (f : Family K n) (u x : Values K n) :
    (f.assign u).value = x ↔ f.Holds x ∧ ∀ i, f.free i = true → x i = u i := by
  induction f with
  | empty => simp [Holds]; exact Subsingleton.elim _ _
  | push p f ih =>
    cases p with
    | none =>
      simp only [assign, Measured.bind, Measured.pure, cons_iff, ih, Holds, Forces, free,
        Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Option.isNone_none, true_implies,
        Fin.tail]
      tauto
    | some r =>
      simp only [assign, Measured.bind, cons_iff, Holds, Forces, free, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ, Option.isNone_some, Bool.false_eq_true, false_implies,
        true_and]
      constructor
      · rintro ⟨h,e⟩
        exact ⟨⟨e ▸ h, (ih _ _).mp e |>.1⟩, (ih _ _).mp e |>.2⟩
      · rintro ⟨⟨h,hf⟩,he⟩
        have e := (ih (Fin.tail u) (Fin.tail x)).mpr ⟨hf,he⟩
        exact ⟨by rw [e]; exact h,e⟩

theorem assign_cost (f : Family K n) (u : Values K n) :
    (f.assign u).cost = ∑ i, if f.free i then 0 else (n - 1 - i.val) := by
  induction f with
  | empty => simp [assign, Measured.pure]
  | @push n p f ih =>
    rw [Fin.sum_univ_succ]
    have val (i : Fin n) : n+1-1-i.succ.val = n-1-i.val := by rw [Fin.val_succ]; omega
    cases p <;>
      simp only [assign, Measured.bind, Measured.pure, ih, free, Fin.cons_zero,
        Fin.cons_succ, val] <;> simp [Nat.add_comm]

theorem assign_bound (f : Family K n) (u : Values K n) :
    (f.assign u).cost ≤ n * (n-1) / 2 := by
  rw [assign_cost]
  calc
    _ ≤ ∑ i : Fin n, (n - 1 - i.val) := sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => n-1-i), sum_range_reflect (fun i => i),
        sum_range_id]

end Family

variable [DecidableEq K] {rows : System K n}

theorem inconsistent :
    (eliminate rows).value = none ↔ ¬∃ x, Solves rows x := by
  constructor
  · rintro e ⟨x,h⟩
    rw [eliminate_spec,e] at h
    exact h
  · intro h
    cases e : (eliminate rows).value with
    | none => rfl
    | some f =>
      exfalso
      apply h
      refine ⟨(f.assign 0).value, ?_⟩
      rw [eliminate_spec, e]
      exact ((f.assign_spec _ _).mp rfl).1

theorem solutions {f : Family K n} (e : (eliminate rows).value = some f)
    (u x : Values K n) :
    (f.assign u).value = x ↔ Solves rows x ∧ ∀ i, f.free i = true → x i = u i := by
  rw [f.assign_spec, eliminate_spec, e]
  rfl

theorem unique {f : Family K n} (e : (eliminate rows).value = some f) :
    (∃! x, Solves rows x) ↔ ∀ i, f.free i = false := by
  constructor
  · rintro ⟨x,_,h⟩ i
    cases hi : f.free i with
    | false => rfl
    | true =>
      have eq (u : Values K n) : x i = u i := by
        have hx := (solutions e u _).mp rfl
        exact (congrFun (h _ hx.1).symm i).trans (hx.2 i hi)
      exact absurd ((eq (fun _ => 0)).symm.trans (eq (fun _ => 1))) zero_ne_one
  · intro h
    refine ⟨(f.assign 0).value, ((solutions e _ _).mp rfl).1, fun x hx => ?_⟩
    exact ((solutions e _ _).mpr ⟨hx,by simp [h]⟩).symm

end AlgorithmAnalysis.Gaussian
