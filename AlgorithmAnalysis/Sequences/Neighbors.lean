module
public import AlgorithmAnalysis.Core.Cost

/-!
# Nearest previous keys and stock spans

The stack keeps the same first answer as a backward scan for every query.
When the current key hides a suffix of older candidates, none of them can
answer a later query before the current key. A failed test pops a candidate.
-/

@[expose] public section
namespace AlgorithmAnalysis.Neighbors
open Measured
variable {α β : Type}

inductive Comparison where | test

/-- If neither adjacent pair passes the test, the outer pair fails it too. -/
def Dominance (r : α → α → Bool) :=
  ∀ a b c, r a b ≠ true → r b c ≠ true → r a c ≠ true

def prune (r : α → α → Bool) (x : α) : List α → Measured Comparison (List α)
  | [] => Measured.pure []
  | a :: s => (tick Comparison (r a x)).bind fun keep =>
    if keep then Measured.pure (a :: s) else prune r x s

theorem prune_spec {r : α → α → Bool} (hr : Dominance r) (x : α) (s : List α) :
    (prune r x s).value.head? = s.find? (r · x) ∧
    (∀ q, r x q ≠ true → (prune r x s).value.find? (r · q) = s.find? (r · q)) ∧
    (prune r x s).cost + (prune r x s).value.length =
      s.length + if (prune r x s).value.length = 0 then 0 else 1 := by
  induction s with
  | nil => simp [prune, Measured.pure]
  | cons a s ih =>
    obtain ⟨top, view, c⟩ := ih
    by_cases h : r a x = true
    · simp [prune, Measured.bind, tick, Measured.pure, List.find?_cons, h, Nat.add_comm]
    simp only [prune, Measured.bind, tick, h, Bool.false_eq_true, ite_false, List.length_cons]
    refine ⟨top.trans (List.find?_cons_of_neg (p := (r · x)) h).symm, fun q f => ?_, by omega⟩
    exact (view q f).trans (List.find?_cons_of_neg (p := (r · q)) (hr a x q h f)).symm

def scan (r : α → α → Bool) (emit : α → Option α → β) (s : List α) :
    List α → Measured Comparison (List β)
  | [] => Measured.pure []
  | x :: xs => (prune r x s).bind fun t =>
    (scan r emit (x :: t) xs).map (emit x t.head? :: ·)

def backward (r : α → α → Bool) (emit : α → Option α → β) (past : List α) :
    List α → List β
  | [] => []
  | x :: xs => emit x (past.find? (r · x)) :: backward r emit (x :: past) xs

theorem scan_spec {r : α → α → Bool} (hr : Dominance r) (emit : α → Option α → β)
    (s past xs : List α) (view : ∀ q, s.find? (r · q) = past.find? (r · q)) :
    (scan r emit s xs).value = backward r emit past xs ∧
    (scan r emit s xs).cost ≤ 2 * xs.length + (s.length - 2) := by
  induction xs generalizing s past with
  | nil => simp [scan, backward, Measured.pure]
  | cons x xs ih =>
    obtain ⟨top, keep, c⟩ := prune_spec hr x s
    have next : ∀ q, (x :: (prune r x s).value).find? (r · q) =
        (x :: past).find? (r · q) := by
      intro q
      by_cases h : r x q = true
      · simp [h]
      rw [List.find?_cons_of_neg (p := (r · q)) h, List.find?_cons_of_neg (p := (r · q)) h,
        keep q h, view]
    obtain ⟨v, b⟩ := ih _ _ next
    simp only [List.length_cons] at b
    simp only [scan, backward, Measured.bind, Measured.map, top, view, v, List.length_cons]
    split at c <;> exact ⟨trivial, by omega⟩

theorem comparisons {r : α → α → Bool} (hr : Dominance r) (emit : α → Option α → β)
    (xs : List α) : (scan r emit [] xs).cost ≤ 2 * xs.length - 3 := by
  match xs with
  | [] => simp [scan, Measured.pure]
  | [x] => simp [scan, prune, Measured.pure, Measured.bind, Measured.map]
  | x :: y :: tail =>
    have cost (s : List α) := (scan_spec hr emit s s tail (fun _ => rfl)).2
    by_cases h : r x y = true
    · simpa [scan, prune, Measured.pure, tick, Measured.bind, Measured.map, h,
        Nat.mul_add, Nat.add_comm] using (show 1 + (scan r emit [y,x] tail).cost ≤
          2 * (tail.length + 1 + 1) - 3 from by have := cost [y,x]; simp at this; omega)
    · simp only [scan, prune, Measured.pure, tick, Measured.bind, Measured.map, ite_eq_right h, List.length_cons]
      have := cost [y]
      simp at this
      omega

theorem backward_get (r : α → α → Bool) (emit : α → Option α → β)
    (past xs : List α) {i : Nat} (hi : i < xs.length) :
    (backward r emit past xs)[i]? =
      some (emit xs[i] (((xs.take i).reverse ++ past).find? (r · xs[i]))) := by
  induction xs generalizing i past with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [backward]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simpa [backward] using ih (x :: past) hi

abbrev Entry := Int × Nat

def smaller (a b : Entry) := decide (a.1 < b.1)
def greater (a b : Entry) := decide (b.1 < a.1)

theorem smaller_dominates : Dominance smaller := by
  intro a b c
  simp [smaller]
  omega

theorem greater_dominates : Dominance greater := by
  intro a b c
  simp [greater]
  omega

/-- Return the value and zero-based index of the nearest strictly smaller key on the left. -/
def nearest (xs : List Int) := scan smaller (fun _ prev => prev) [] xs.zipIdx

def span (today : Entry) (prev : Option Entry) :=
  today.2 + 1 - (prev.map (·.2 + 1)).getD 0

/-- Count today and the preceding consecutive days with price at most today's price. -/
def stockSpans (xs : List Int) := scan greater span [] xs.zipIdx

theorem nearest_spec (xs : List Int) :
    (nearest xs).value = backward smaller (fun _ prev => prev) [] xs.zipIdx ∧
    (nearest xs).cost ≤ 2 * xs.length - 3 := by
  refine ⟨(scan_spec smaller_dominates _ [] [] xs.zipIdx (fun _ => rfl)).1, ?_⟩
  simpa [nearest] using comparisons smaller_dominates (fun _ prev => prev) xs.zipIdx

theorem stockSpans_spec (xs : List Int) :
    (stockSpans xs).value = backward greater span [] xs.zipIdx ∧
    (stockSpans xs).cost ≤ 2 * xs.length - 3 := by
  refine ⟨(scan_spec greater_dominates _ [] [] xs.zipIdx (fun _ => rfl)).1, ?_⟩
  simpa [stockSpans] using comparisons greater_dominates span xs.zipIdx

theorem plateau {r : Entry → Entry → Bool} (emit : Entry → Option Entry → β)
    (a b : Int) (h : ∀ i, r (a,0) (b,i) = true)
    (f : ∀ i j, r (b,i) (b,j) = false) (k : Nat) :
    (scan r emit [] (a :: b :: List.replicate k b).zipIdx).cost = 2 * k + 1 := by
  have tail (i : Nat) :
      (scan r emit [(b,i),(a,0)] ((List.replicate k b).zipIdx (i + 1))).cost = 2 * k := by
    induction k generalizing i with
    | zero => simp [scan, Measured.pure]
    | succ k ih =>
      simp [List.replicate_succ, scan, prune, tick, Measured.bind, Measured.map,
        Measured.pure, f, h, ih]
      omega
  simpa [scan, prune, Measured.bind, tick, Measured.pure, Measured.map, h, Nat.add_comm] using
    tail 1

theorem nearest_sharp (k : Nat) :
    (nearest (0 :: 1 :: List.replicate k 1)).cost = 2 * k + 1 :=
  plateau (r := smaller) _ _ _ (fun _ => rfl) (fun _ _ => rfl) _

theorem stockSpans_sharp (k : Nat) :
    (stockSpans (1 :: 0 :: List.replicate k 0)).cost = 2 * k + 1 :=
  plateau (r := greater) _ _ _ (fun _ => rfl) (fun _ _ => rfl) _

end AlgorithmAnalysis.Neighbors
