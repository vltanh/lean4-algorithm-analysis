module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.List.MinMax

/-!
# Sliding window aggregation

The front stack caches suffix aggregates. The back stack needs only its total
since it transfers as a whole. The order of combination is significant.
Each call to `Option.merge op` costs one unit, even with an empty argument.
-/

@[expose] public section
namespace AlgorithmAnalysis.Windows
open Measured
variable {α β : Type}

inductive Combine where | pair

structure State (α : Type) where
  front : List (Option α)
  back : List α
  total : Option α

def top (s : List (Option α)) := s.head?.join

variable (op : α → α → α)

def reduce : List α → Option α
  | [] => none
  | x :: xs => Option.merge op (some x) (reduce xs)

theorem reduce_append [Std.Associative op] (xs ys : List α) :
    reduce op (xs ++ ys) = Option.merge op (reduce op xs) (reduce op ys) := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    rw [List.cons_append, reduce, reduce, ih, Std.Associative.assoc (op := Option.merge op)]

def cache : List α → Measured Combine (List (Option α))
  | [] => Measured.pure []
  | x :: xs => (cache xs).bind fun s =>
    tick Combine (Option.merge op (some x) (top s) :: s)

theorem cache_spec (xs : List α) :
    top (cache op xs).value = reduce op xs ∧ (cache op xs).cost = xs.length ∧
    (cache op xs).value.tail = (cache op xs.tail).value := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    refine ⟨?_, by simp [cache, Measured.bind, tick, ih.2.1], rfl⟩
    exact congrArg (Option.merge op (some x)) ih.1

def Valid (q : State α) (xs : List α) :=
  ∃ ys, xs = ys ++ q.back.reverse ∧ q.front = (cache op ys).value ∧
    q.total = reduce op q.back.reverse

def push (q : State α) (x : α) : Measured Combine (State α) :=
  tick Combine ⟨q.front, x :: q.back, Option.merge op q.total (some x)⟩

def pop (q : State α) : Measured Combine (State α) :=
  match q.front with
  | [] => (cache op q.back.reverse).map fun s => ⟨s.tail, [], none⟩
  | _ :: s => Measured.pure {q with front := s}

def read (q : State α) : Measured Combine (Option α) :=
  tick Combine (Option.merge op (top q.front) q.total)

variable {op} {q : State α} {xs : List α}

theorem Valid.push_spec [Std.Associative op] (ok : Valid op q xs) (x : α) :
    Valid op (push op q x).value (xs ++ [x]) := by
  obtain ⟨ys, rfl, f, t⟩ := ok
  refine ⟨ys, by simp [push, tick], f, ?_⟩
  simp [push, tick, t, reduce_append, reduce]

theorem Valid.read_spec [Std.Associative op] (ok : Valid op q xs) :
    (read op q).value = reduce op xs := by
  obtain ⟨ys, rfl, f, t⟩ := ok
  simp [read, tick, f, t, (cache_spec op ys).1, reduce_append]

theorem Valid.pop_spec (ok : Valid op q xs) :
    Valid op (pop op q).value xs.tail ∧
    (pop op q).cost + (pop op q).value.back.length = q.back.length := by
  obtain ⟨ys, rfl, f, t⟩ := ok
  cases ys with
  | nil =>
    have h : q.front = [] := f
    simp only [pop, h, Measured.map, List.nil_append]
    refine ⟨⟨q.back.reverse.tail, by simp, (cache_spec op _).2.2, rfl⟩, ?_⟩
    simp [(cache_spec op _).2.1]
  | cons y ys =>
    simp only [pop, f, cache, Measured.bind, tick, Measured.pure]
    exact ⟨⟨ys, rfl, rfl, t⟩, Nat.zero_add _⟩

/-- Apply `f` to each complete window of width `k + 1` in order. -/
def slices (f : List α → β) (k : Nat) : List α → List β
  | [] => []
  | x :: xs => if k ≤ xs.length then f ((x :: xs).take (k + 1)) :: slices f k xs else []

theorem slices_short (f : List α → β) (k : Nat) (h : xs.length ≤ k) :
    slices f k xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.length_cons] at h
    rw [slices, ite_eq_right (by omega)]

theorem slices_full (f : List α → β) (past : List α) (x : α) (xs : List α) :
    slices f past.length (past ++ x :: xs) =
      f (past ++ [x]) :: slices f past.length ((past ++ [x]).tail ++ xs) := by
  cases past with
  | nil => simp [slices]
  | cons y ys =>
    have eq := List.take_length_add_append (l₁ := ys) (l₂ := x :: xs) 1
    rw [List.cons_append, slices, ite_eq_left (by simp)]
    simp [eq]

variable (op)
def run (q : State α) (need : Nat) : List α → Measured Combine (List (Option α))
  | [] => Measured.pure []
  | x :: tail => (push op q x).bind fun t =>
    match need with
    | n + 1 => run t n tail
    | 0 => (read op t).bind fun y => (pop op t).bind fun p =>
      (run p 0 tail).map (y :: ·)

theorem run_spec [Std.Associative op] {past : List α} (ok : Valid op q past)
    (need : Nat) (xs : List α) :
    (run op q need xs).value = slices (reduce op) (past.length + need) (past ++ xs) ∧
    (run op q need xs).cost ≤ 3 * xs.length + q.back.length := by
  induction xs generalizing q past need with
  | nil =>
    rw [List.append_nil, slices_short _ _ (by omega)]
    exact ⟨rfl, Nat.zero_le _⟩
  | cons x xs ih =>
    have pushed := ok.push_spec x
    have rear : (push op q x).value.back.length = q.back.length + 1 := rfl
    cases need with
    | succ n =>
      obtain ⟨v, b⟩ := ih pushed n
      simp only [run, Measured.bind]
      have c : (push op q x).cost = 1 := rfl
      refine ⟨v.trans ?_, by rw [List.length_cons]; omega⟩
      rw [show (past ++ [x]).length + n = past.length + (n+1) by simp; omega]
      simp
    | zero =>
      obtain ⟨popped, price⟩ := pushed.pop_spec
      obtain ⟨v,b⟩ := ih popped 0
      have len : (past ++ [x]).tail.length = past.length := by simp
      rw [len] at v
      have p : (push op q x).cost = 1 := rfl
      have t : (read op (push op q x).value).cost = 1 := rfl
      simp only [run, Measured.bind, Measured.map, v, pushed.read_spec, Nat.add_zero,
        slices_full, List.length_cons]
      exact ⟨trivial, by omega⟩

/-- A width of zero produces no windows. -/
def aggregate (width : Nat) (xs : List α) : Measured Combine (List (Option α)) :=
  match width with
  | 0 => Measured.pure []
  | k + 1 => run op ⟨[], [], none⟩ k xs

theorem aggregate_spec [Std.Associative op] (k : Nat) (xs : List α) :
    (aggregate op (k+1) xs).value = slices (reduce op) k xs ∧
    (aggregate op (k+1) xs).cost ≤ 3 * xs.length := by
  simpa [aggregate] using run_spec op
    (show Valid op ⟨[], [], none⟩ [] from ⟨[], rfl, rfl, rfl⟩) k xs

theorem slices_get (f : List α → β) (k i : Nat) (xs : List α) :
    (slices f k xs)[i]? =
      if i + k < xs.length then some (f ((xs.drop i).take (k + 1))) else none := by
  induction xs generalizing i with
  | nil => simp [slices]
  | cons x xs ih =>
    by_cases h : k ≤ xs.length
    · rw [slices, ite_eq_left h]
      cases i with
      | zero => simp; omega
      | succ i => simpa [Nat.succ_add] using ih i
    · simp [slices, h, show ¬i + k < xs.length + 1 by omega]

def minima [Min α] (width : Nat) (xs : List α) := aggregate min width xs
def maxima [Max α] (width : Nat) (xs : List α) := aggregate max width xs

theorem minima_spec [Min α] [Std.Associative (min : α → α → α)] (k : Nat) (xs : List α) :
    (minima (k+1) xs).value = slices List.min? k xs ∧
    (minima (k+1) xs).cost ≤ 3 * xs.length := by
  have h : reduce (min : α → α → α) = List.min? := by
    funext ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [reduce, ih, List.min?_cons]
      cases ys.min? <;> rfl
  simpa only [minima, h] using aggregate_spec min k xs

theorem maxima_spec [Max α] [Std.Associative (max : α → α → α)] (k : Nat) (xs : List α) :
    (maxima (k+1) xs).value = slices List.max? k xs ∧
    (maxima (k+1) xs).cost ≤ 3 * xs.length := by
  have h : reduce (max : α → α → α) = List.max? := by
    funext ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [reduce, ih, List.max?_cons]
      cases ys.max? <;> rfl
  simpa only [maxima, h] using aggregate_spec max k xs

end AlgorithmAnalysis.Windows
