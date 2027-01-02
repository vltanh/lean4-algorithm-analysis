module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Chain

/-! Reflected binary order and the cost of visiting nested submasks. -/
@[expose] public section
namespace AlgorithmAnalysis.Enumeration
open Measured

abbrev Word := List Bool
inductive Flip : Word → Word → Prop
  | front (a b : Bool) (s : Word) (diff : a ≠ b) : Flip (a::s) (b::s)
  | later (x : Bool) {s t : Word} (h : Flip s t) : Flip (x::s) (x::t)

theorem Flip.symm {s t : Word} (h : Flip s t) : Flip t s := by
  induction h with
  | front _ _ _ ne => exact .front _ _ _ ne.symm
  | later x _ ih => exact .later x ih

def gray : ℕ → List Word
  | 0 => [[]]
  | n+1 =>
    let g := gray n
    g.map (false :: ·) ++ g.reverse.map (true :: ·)

theorem gray_length (n : ℕ) : (gray n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gray,ih,Nat.pow_succ,Nat.mul_two]

theorem gray_nodup (n : ℕ) : (gray n).Nodup := by
  induction n with
  | zero => simp [gray]
  | succ n ih =>
    rw [gray,List.nodup_append]
    refine ⟨ih.map (by intro a b e; simpa using e),(List.nodup_reverse.mpr ih).map
      (by intro a b e; simpa using e),?_⟩
    intro a ha b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem gray_complete (n : ℕ) (w : Word) : w ∈ gray n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [gray]
  | succ n ih =>
    cases w with
    | nil => simp [gray]
    | cons b xs => cases b <;> simp [gray,ih]

theorem gray_chain (n : ℕ) : (gray n).IsChain Flip := by
  induction n with
  | zero => simp [gray]
  | succ n ih =>
    rw [gray,List.isChain_append]
    refine ⟨(List.isChain_map _).mpr (ih.imp fun _ _ h => .later false h),
      (List.isChain_map _).mpr (List.isChain_reverse.mpr (ih.imp fun _ _ h => .later true h.symm)),?_⟩
    intro x hx y hy
    simp only [List.getLast?_map,List.head?_map,List.head?_reverse,Option.mem_def] at hx hy
    cases he : (gray n).getLast? <;> simp [he] at hx hy
    subst x
    subst y
    exact .front _ _ _ (by decide)

inductive Yield | word
def emit (n : ℕ) := Measured.batch (tick Yield) (gray n)
theorem emit_spec (n : ℕ) :
    (emit n).value = gray n ∧ (emit n).cost = 2^n := by
  rw [emit]
  obtain ⟨h,c⟩ := batch_exact (tick Yield) (gray n)
  simp [h,c,tick,gray_length]

/-- A mask is a list of active positions in their original order. -/
def submasks (xs : List ℕ) := Measured.batch (tick Yield) xs.sublists
theorem submasks_spec (xs : List ℕ) (h : xs.Nodup) :
    (submasks xs).value.Nodup ∧ (∀ ys, ys ∈ (submasks xs).value ↔ ys.Sublist xs) ∧
    (submasks xs).cost = 2^xs.length := by
  unfold submasks
  obtain ⟨v,c⟩ := batch_exact (tick Yield) xs.sublists
  simp [v,c,tick,h.sublists,List.mem_sublists]

def nested (xs : List ℕ) := Measured.batch submasks xs.sublists

private theorem triples (xs : List ℕ) :
    (xs.sublists.map fun l => 2^l.length).sum = 3^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.sublists_cons,List.length_cons,Nat.pow_succ,← ih]
    generalize xs.sublists = s
    induction s with
    | nil => simp
    | cons h t ht =>
      simp only [List.bind_eq_flatMap,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
        List.sum_cons,List.length_cons,Nat.pow_succ] at ht ⊢
      rw [ht]
      omega

theorem nested_spec (xs : List ℕ) :
    (nested xs).value = xs.sublists.map List.sublists ∧ (nested xs).cost = 3^xs.length := by
  have pair : ∀ ys, (submasks ys).value = ys.sublists ∧
      (submasks ys).cost = 2^ys.length := by
    intro ys
    unfold submasks
    obtain ⟨v,c⟩ := batch_exact (tick Yield) ys.sublists
    simp [v,c,tick]
  unfold nested
  obtain ⟨v,c⟩ := batch_exact submasks xs.sublists
  simp only [v,c,fun ys => (pair ys).1,fun ys => (pair ys).2,triples]
  exact ⟨trivial,trivial⟩

inductive Write | bit

def materialize (n : ℕ) :=
  Measured.batch (Measured.batch (tick Write)) (gray n)

theorem materialize_spec (n : ℕ) :
    (materialize n).value = gray n ∧ (materialize n).cost = 2^n*n := by
  obtain ⟨v,c⟩ := batch_exact (Measured.batch (tick Write)) (gray n)
  have one (w : Word) :
      (Measured.batch (tick Write) w).value = w ∧
      (Measured.batch (tick Write) w).cost = w.length := by
    obtain ⟨a,b⟩ := batch_exact (tick Write) w
    simp [a,b,tick]
  have sizes : (gray n).map List.length = (gray n).map (fun _ => n) :=
    List.map_congr_left (fun _ h => (gray_complete _ _).mp h)
  simp [materialize,v,c,(fun w => (one w).1),(fun w => (one w).2),sizes,gray_length]

end AlgorithmAnalysis.Enumeration
