module
public import AlgorithmAnalysis.Core.Divide
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Pairwise

/-!
# Sorting with comparison counts

Each decision between keys contributes one comparison. The budgets
exclude list traversal, allocation and concatenation. Ties go to the
left input of a merge and the right side of a pivot partition.
-/

@[expose] public section
namespace AlgorithmAnalysis.Ordering
open Divide
variable {α : Type} [LinearOrder α]

inductive Compare | key

def Ordered (xs ys : List α) := ys.Perm xs ∧ ys.Pairwise (· ≤ ·)

def pairs (n : ℕ) := n * (n - 1) / 2

def insert (a : α) : List α → Measured Compare (List α)
  | [] => .pure [a]
  | b :: l =>
    (Measured.mk (decide (a ≤ b)) 1).bind fun first =>
      if first then .pure (a :: b :: l) else (insert a l).map (b :: ·)

def insertion : List α → Measured Compare (List α)
  | [] => .pure []
  | x :: l => (insertion l).bind (insert x)

def merge : List α → List α → Measured Compare (List α)
  | [], l | l, [] => .pure l
  | a :: l, b :: r =>
    (Measured.mk (decide (a ≤ b)) 1).bind fun first =>
      if first then (merge l (b :: r)).map (a :: ·) else (merge (a :: l) r).map (b :: ·)
termination_by l r => l.length + r.length

def mergeRule : Rule Compare (List α) (List α) List.length := fun l =>
  if h : l.length ≤ 1 then .pure (.done l) else
    let n := l.length / 2
    .pure (.fork (l.take n) (l.drop n) (by simp [n]; omega) (by simp [n]; omega) merge)

def mergeSort (xs : List α) := solve mergeRule xs

def partition (a : α) : List α → Measured Compare (List α × List α)
  | [] => .pure ([], [])
  | x :: l =>
    (Measured.mk (decide (x < a)) 1).bind fun small =>
      (partition a l).map fun p => if small then (x :: p.1, p.2) else (p.1, x :: p.2)

theorem partition_spec (a : α) (l : List α) :
    let p := partition a l
    p.cost = l.length ∧ (p.value.1 ++ p.value.2).Perm l ∧
    (∀ x ∈ p.value.1, x < a) ∧ (∀ x ∈ p.value.2, a ≤ x) := by
  induction l with
  | nil => simp [partition, Measured.pure]
  | cons x l ih =>
    obtain ⟨cost, perm, left, right⟩ := ih
    by_cases h : x < a
    · simp only [partition, Measured.bind, Measured.map, decide_eq_true h, ↓reduceIte,
        List.length_cons, cost, List.cons_append]
      refine ⟨Nat.add_comm _ _, perm.cons _, ?_, right⟩
      simpa using And.intro h left
    simp only [partition, Measured.bind, Measured.map, decide_eq_false h, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, cost]
    refine ⟨Nat.add_comm _ _, List.perm_middle.trans (perm.cons _), left, ?_⟩
    simpa using And.intro (le_of_not_gt h) right

def quickRule : Rule Compare (List α) (List α) List.length
  | [] => .pure (.done [])
  | x :: l =>
    let p := partition x l
    have len := (partition_spec x l).2.1.length_eq
    have hl : p.value.1.length + p.value.2.length = l.length := by simpa [p] using len
    ⟨.fork p.value.1 p.value.2 (by simp; omega) (by simp; omega)
      (fun a b => .pure (a ++ x :: b)), p.cost⟩

def quickSort (xs : List α) := solve quickRule xs

theorem pairs_succ (n : ℕ) : pairs (n + 1) = n + pairs n := by
  have square : n * (n - 1) + n = n * n := by
    cases n with
    | zero => rfl
    | succ n => simp [Nat.mul_succ]
  unfold pairs
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

theorem pairs_add (p q : ℕ) : pairs (p + q) = pairs p + pairs q + p * q := by
  induction q with
  | zero => simp [pairs]
  | succ q ih =>
    rw [← Nat.add_assoc, pairs_succ, pairs_succ, ih, Nat.mul_succ]
    omega

theorem Ordered.unique {l a b : List α} (ha : Ordered l a) (hb : Ordered l b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) ha.2 hb.2 (ha.1.trans hb.1.symm)

theorem Ordered.cons {l t : List α} {x : α} (h : Ordered l t) (first : ∀ y ∈ l, x ≤ y) :
    Ordered (x :: l) (x :: t) :=
  ⟨h.1.cons _, List.pairwise_cons.mpr ⟨fun _ hy => first _ (h.1.subset hy), h.2⟩⟩

theorem Ordered.perm {l r t : List α} (h : Ordered l t) (p : l.Perm r) : Ordered r t :=
  ⟨h.1.trans p, h.2⟩

theorem insert_spec (x : α) (l : List α) (sorted : l.Pairwise (· ≤ ·)) :
    (insert x l).Ensures l.length (Ordered (x :: l)) := by
  induction l with
  | nil => exact ⟨le_rfl, .refl _, List.pairwise_singleton _ _⟩
  | cons a l ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    simp only [insert, Measured.bind, decide_eq_true_eq, Measured.Ensures, List.length_cons]
    split
    next h =>
      have base : Ordered (a :: l) (a :: l) := ⟨.refl _, sorted⟩
      refine ⟨by simp [Measured.pure], base.cons ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | p
      · exact h
      exact h.trans (first _ p)
    next h =>
      obtain ⟨cost, spec⟩ := ih tail
      simp only [Measured.map]
      refine ⟨by omega, (spec.cons ?_).perm (.swap _ _ _)⟩
      simpa using And.intro (le_of_not_ge h) first

theorem insertion_spec (l : List α) : (insertion l).Ensures (pairs l.length) (Ordered l) := by
  induction l with
  | nil => exact ⟨by simp [pairs, insertion, Measured.pure], .refl _, .nil⟩
  | cons x l ih =>
    obtain ⟨cost, sorted⟩ := ih
    obtain ⟨more, spec⟩ := insert_spec x _ sorted.2
    rw [sorted.1.length_eq] at more
    rw [insertion, List.length_cons, pairs_succ]
    exact ⟨by simp only [Measured.bind]; omega, spec.perm (sorted.1.cons _)⟩

theorem merge_spec (l r : List α) (a : l.Pairwise (· ≤ ·)) (b : r.Pairwise (· ≤ ·)) :
    (merge l r).Ensures (l.length + r.length - 1) (Ordered (l ++ r)) := by
  induction l, r using merge.induct with
  | case1 r =>
    rw [merge, List.nil_append]
    exact ⟨Nat.zero_le _, .refl _, b⟩
  | case2 l ne =>
    rw [merge.eq_2 l ne, List.append_nil]
    exact ⟨Nat.zero_le _, .refl _, a⟩
  | case3 x l y r ihl ihr =>
    obtain ⟨ax, al⟩ := List.pairwise_cons.mp a
    obtain ⟨byHead, br⟩ := List.pairwise_cons.mp b
    rw [merge]
    simp only [Measured.bind, decide_eq_true_eq, Measured.Ensures, List.length_cons]
    split
    next h =>
      obtain ⟨cost, spec⟩ := ihl al b
      simp only [List.length_cons] at cost
      simp only [Measured.map]
      refine ⟨by omega, spec.cons ?_⟩
      intro i hi
      rcases List.mem_append.mp hi with e | e
      · exact ax _ e
      rcases List.mem_cons.mp e with rfl | e
      · exact h
      exact h.trans (byHead _ e)
    next h =>
      obtain ⟨cost, spec⟩ := ihr a br
      simp only [List.length_cons] at cost
      simp only [Measured.map]
      have yx := le_of_not_ge h
      refine ⟨by omega, (spec.cons ?_).perm List.perm_middle.symm⟩
      intro i hi
      rcases List.mem_append.mp hi with e | e
      · rcases List.mem_cons.mp e with rfl | e
        · exact yx
        exact yx.trans (ax _ e)
      exact byHead _ e

/-- Both halves have at most the ceiling of half the input size. -/
theorem merge_budget (n p q c : ℕ) (big : 1 < n) (left : p = n / 2)
    (sum : p + q = n) (cost : c ≤ p + q - 1) :
    0 + p * Nat.clog 2 p + q * Nat.clog 2 q + c ≤ n * Nat.clog 2 n := by
  have a := Nat.mul_le_mul_left p
    (Nat.clog_mono_right 2 (show p ≤ (n + 2 - 1) / 2 by omega))
  have b := Nat.mul_le_mul_left q
    (Nat.clog_mono_right 2 (show q ≤ (n + 2 - 1) / 2 by omega))
  rw [Nat.clog_of_one_lt (by decide) big, Nat.mul_succ]
  have together := Nat.add_le_add a b
  rw [← Nat.add_mul, sum] at together
  omega

theorem mergeSort_spec (l : List α) :
    (mergeSort l).Ensures (l.length * Nat.clog 2 l.length) (Ordered l) := by
  apply solve_spec mergeRule Ordered (fun xs => xs.length * Nat.clog 2 xs.length)
  intro xs
  unfold mergeRule
  split
  next small =>
    refine ⟨Nat.zero_le _, .refl _, ?_⟩
    match xs with
    | [] => exact .nil
    | [a] => exact List.pairwise_singleton _ _
    | a :: b :: tail => simp at small
  next big =>
    simp only [Measured.pure, Plan.Local]
    intro a b ha hb
    obtain ⟨cost, spec⟩ := merge_spec a b ha.2 hb.2
    rw [ha.1.length_eq, hb.1.length_eq] at cost
    refine ⟨merge_budget _ _ _ _ (lt_of_not_ge big) ?_ ?_ cost, spec.perm ?_⟩
    · rw [List.length_take]; omega
    · rw [List.length_take, List.length_drop]; omega
    · simpa only [List.take_append_drop] using ha.1.append hb.1

theorem quickSort_spec (l : List α) : (quickSort l).Ensures (pairs l.length) (Ordered l) := by
  apply solve_spec quickRule Ordered (fun xs => pairs xs.length)
  intro xs
  cases xs with
  | nil => exact ⟨Nat.zero_le _, .refl _, .nil⟩
  | cons x xs =>
    simp only [quickRule, Plan.Local, Measured.pure]
    intro a b ha hb
    obtain ⟨cost, perm, left, right⟩ := partition_spec x xs
    have len := perm.length_eq
    rw [List.length_append] at len
    refine ⟨?_, List.perm_middle.trans (((ha.1.append hb.1).trans perm).cons _), ?_⟩
    · rw [List.length_cons, pairs_succ, cost, ← len, pairs_add]
      omega
    · have lower : ∀ y ∈ x :: b, x ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact le_rfl
        exact right y (hb.1.subset h)
      apply List.pairwise_append.mpr
      refine ⟨ha.2, List.pairwise_cons.mpr ⟨fun _ h => right _ (hb.1.subset h), hb.2⟩, ?_⟩
      intro i hi j hj
      exact (left i (ha.1.subset hi)).le.trans (lower j hj)

theorem agree (l : List α) :
    (insertion l).value = (mergeSort l).value ∧ (quickSort l).value = (mergeSort l).value :=
  ⟨(insertion_spec l).2.unique (mergeSort_spec l).2,
    (quickSort_spec l).2.unique (mergeSort_spec l).2⟩

section Adaptive

/-- Count strict inversions by their left endpoints. -/
def inversions : List α → ℕ
  | [] => 0
  | x :: l => (l.filter fun y => y < x).length + inversions l

/-- Each smaller key incurs a comparison. The first key at least as
large as the inserted key incurs one more, when it exists. -/
theorem insert_count (x : α) (l : List α) (sorted : l.Pairwise (· ≤ ·)) :
    (insert x l).cost = min ((l.filter fun y => y < x).length + 1) l.length := by
  induction l with
  | nil => simp [insert, Measured.pure]
  | cons a l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    by_cases h : x ≤ a
    · have none : (l.filter fun y => y < x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        exact fun e => (h.trans (first _ hy)).not_gt (of_decide_eq_true e)
      simp [insert, Measured.bind, Measured.pure, h, not_lt.mpr h, none]
    simp only [insert, Measured.bind, Measured.map, decide_eq_false h, Bool.false_eq_true,
      ↓reduceIte, ih rest, List.filter_cons, decide_eq_true (lt_of_not_ge h), List.length_cons]
    omega

theorem insertion_adaptive (l : List α) :
    inversions l ≤ (insertion l).cost ∧ (insertion l).cost ≤ inversions l + (l.length - 1) := by
  induction l with
  | nil => simp [insertion, inversions, Measured.pure]
  | cons x l ih =>
    obtain ⟨perm, sorted⟩ := (insertion_spec l).2
    have count := insert_count x _ sorted
    rw [(perm.filter _).length_eq, perm.length_eq] at count
    have length := List.length_filter_le (fun y => decide (y < x)) l
    simp only [insertion, Measured.bind, count, inversions, List.length_cons]
    cases l with
    | nil => simp [insertion, inversions, Measured.pure]
    | cons a l => simp only [List.length_cons] at *; omega

end Adaptive

section Sharpness

theorem insert_last (x : α) (l : List α) (last : ∀ y ∈ l, y < x) :
    (insert x l).cost = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have lt := last a List.mem_cons_self
    have rest := ih fun _ h => last _ (List.mem_cons_of_mem _ h)
    simp [insert, Measured.bind, Measured.map, not_le.mpr lt, rest, Nat.add_comm]

/-- In reverse strict order, every inserted key crosses the whole sorted suffix. -/
theorem insertion_decreasing (l : List α) (h : l.Pairwise (· > ·)) :
    (insertion l).cost = pairs l.length := by
  induction l with
  | nil => simp [pairs, insertion, Measured.pure]
  | cons x l ih =>
    obtain ⟨last, rest⟩ := List.pairwise_cons.mp h
    have p := (insertion_spec l).2.1
    have full := insert_last x (insertion l).value (fun _ e => last _ (p.subset e))
    simp only [insertion, Measured.bind, full, p.length_eq, ih rest, List.length_cons, pairs_succ]
    exact Nat.add_comm _ _

theorem partition_sorted (a : α) (l : List α) (first : ∀ y ∈ l, a ≤ y) :
    (partition a l).value = ([], l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have le := first b List.mem_cons_self
    have rest := ih fun _ h => first _ (List.mem_cons_of_mem _ h)
    simp [partition, Measured.bind, Measured.map, not_lt.mpr le, rest]

/-- The first pivot leaves all remaining keys on one side on sorted
input, including an input made entirely of equal keys. -/
theorem quickSort_increasing (l : List α) (h : l.Pairwise (· ≤ ·)) :
    (quickSort l).cost = pairs l.length := by
  suffices ∀ xs : List α, xs.Pairwise (· ≤ ·) → (solve quickRule xs).cost = pairs xs.length from
    this l h
  intro xs
  apply solve_rel quickRule (fun t z => t.Pairwise (· ≤ ·) → z.cost = pairs t.length)
  intro t
  cases t with
  | nil => intro _; simp [quickRule, Measured.pure, pairs]
  | cons a t =>
    simp only [quickRule, Plan.Preserves, Measured.pure]
    intro u v hu hv sorted
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [partition_sorted _ _ first] at hu hv
    have left := hu .nil
    have right := hv tail
    rw [(partition_spec a t).1, left, right, List.length_cons, pairs_succ]
    simp [pairs]

/-- At depth d the subproblem has at most 2^d elements and fills at
least half that capacity. Its balanced halves satisfy the same property
at depth d - 1. -/
theorem merge_halves {n p q d : ℕ} (big : 1 < n) (left : p = n / 2) (sum : p + q = n)
    (fits : n ≤ 2 ^ (d + 1)) (full : 2 ^ (d + 1) ≤ 2 * n) :
    (p ≤ 2 ^ d ∧ 2 ^ d ≤ 2 * p) ∧ (q ≤ 2 ^ d ∧ 2 ^ d ≤ 2 * q) := by
  rw [Nat.pow_succ] at fits full
  cases d with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ d => simp only [Nat.pow_succ] at *; omega

theorem mergeSort_depth (l : List α) :
    let z := mergeSort l
    Ordered l z.value ∧ ∀ d : ℕ, l.length ≤ 2 ^ d → 2 ^ d ≤ 2 * l.length →
      z.cost + 2 ^ d ≤ l.length * d + 1 := by
  apply solve_rel mergeRule (fun xs z => Ordered xs z.value ∧
    ∀ d : ℕ, xs.length ≤ 2 ^ d → 2 ^ d ≤ 2 * xs.length →
      z.cost + 2 ^ d ≤ xs.length * d + 1)
  intro xs
  unfold mergeRule
  split
  next small =>
    simp only [Measured.pure, Plan.Preserves]
    refine ⟨⟨.refl _, ?_⟩, ?_⟩
    · match xs with
      | [] => exact .nil
      | [a] => exact List.pairwise_singleton _ _
      | a :: b :: tail => simp at small
    intro d _ full
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.mul_succ]
      omega
  next big =>
    simp only [Measured.pure, Plan.Preserves]
    rintro a b ⟨ha, ca⟩ ⟨hb, cb⟩
    obtain ⟨cost, spec⟩ := merge_spec a.value b.value ha.2 hb.2
    rw [ha.1.length_eq, hb.1.length_eq] at cost
    refine ⟨spec.perm (by simpa only [List.take_append_drop] using ha.1.append hb.1), ?_⟩
    intro d fits full
    cases d with
    | zero => simp only [Nat.pow_zero] at fits; omega
    | succ d =>
      have left : (xs.take (xs.length / 2)).length = xs.length / 2 := by
        rw [List.length_take]; omega
      have sum : (xs.take (xs.length / 2)).length + (xs.drop (xs.length / 2)).length =
          xs.length := by rw [List.length_drop, left]; omega
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := merge_halves (lt_of_not_ge big) left sum fits full
      have bound := Nat.add_le_add (ca d p hp) (cb d q hq)
      rw [Nat.pow_succ, Nat.mul_succ xs.length d, ← sum, Nat.add_mul]
      omega

/-- The sharper comparison bound for balanced merge sort. -/
theorem mergeSort_comparisons (l : List α) :
    (mergeSort l).cost + 2 ^ Nat.clog 2 l.length ≤ l.length * Nat.clog 2 l.length + 1 := by
  by_cases small : l.length ≤ 1
  · have cost := (mergeSort_spec l).1
    rw [Nat.clog_of_right_le_one small] at cost ⊢
    simpa using cost
  refine (mergeSort_depth l).2 _ (Nat.le_pow_clog (by decide) _) ?_
  have pos := Nat.clog_pos (by decide : 1 < 2) (lt_of_not_ge small)
  have gap := Nat.pow_pred_clog_lt_self 2 (lt_of_not_ge small)
  calc
    _ = 2 ^ (Nat.clog 2 l.length).pred * 2 := by rw [← Nat.pow_succ, Nat.succ_pred_eq_of_pos pos]
    _ ≤ _ := by omega

end Sharpness

section Passes

/-- A pass moves a minimum to the front, preserving all keys including
duplicates. It compares once per element after the first. -/
abbrev Pass (α : Type) := α → List α → Measured Compare (α × List α)

def Extracts (pass : Pass α) :=
  ∀ x l, let r := pass x l
    r.cost = l.length ∧ (r.value.1 :: r.value.2).Perm (x :: l) ∧
      ∀ y ∈ r.value.2, r.value.1 ≤ y

def compareKeys (a b : α) : Measured Compare (α × α) :=
  (Measured.mk (decide (a ≤ b)) 1).map fun first => if first then (a, b) else (b, a)

theorem compareKeys_spec (a b : α) (l : List α) :
    let z := compareKeys a b
    z.cost = 1 ∧ (z.value.1 :: z.value.2 :: l).Perm (a :: b :: l) ∧
      z.value.1 ≤ z.value.2 ∧ z.value.1 ≤ b := by
  simp only [compareKeys, Measured.map, decide_eq_true_eq]
  split
  next h => exact ⟨trivial, .refl _, h, h⟩
  next h => exact ⟨trivial, .swap _ _ _, le_of_not_ge h, le_rfl⟩

/-- Selection carries the current minimum from left to right.
Each comparison puts the other key in the residual list. -/
def selectHead : Pass α
  | a, [] => .pure (a, [])
  | a, b :: l =>
    (compareKeys a b).bind fun z =>
      (selectHead z.1 l).map fun r => (r.1, z.2 :: r.2)

theorem selectHead_spec : Extracts (selectHead (α := α)) := by
  intro a l
  induction l generalizing a with
  | nil => exact ⟨rfl, .refl _, by simp [selectHead, Measured.pure]⟩
  | cons b l ih =>
    obtain ⟨cost, perm, le, _⟩ := compareKeys_spec a b l
    let z := (compareKeys a b).value
    let r := (selectHead z.1 l).value
    obtain ⟨count, order, first⟩ := ih z.1
    have bound : r.1 ≤ z.1 := by
      have mem := order.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp mem with eq | h
      · exact eq.symm.le
      exact first _ h
    simp only [selectHead, Measured.bind, Measured.map, cost, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · change 1 + (selectHead z.1 l).cost = _
      rw [count, Nat.add_comm]
    · exact (List.Perm.swap _ _ _).trans ((order.cons _).trans
        ((List.Perm.swap _ _ _).trans perm))
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact bound.trans le
    exact first _ h

/-- A right-to-left bubble pass compares each key with the adjacent
minimum of the suffix. -/
def bubbleHead : Pass α
  | a, [] => .pure (a, [])
  | a, b :: l =>
    (bubbleHead b l).bind fun r =>
      (compareKeys a r.1).map fun z => (z.1, z.2 :: r.2)

theorem bubbleHead_spec : Extracts (bubbleHead (α := α)) := by
  intro a l
  induction l generalizing a with
  | nil => exact ⟨rfl, .refl _, by simp [bubbleHead, Measured.pure]⟩
  | cons b l ih =>
    obtain ⟨cost, perm, first⟩ := ih b
    obtain ⟨count, order, le, bound⟩ :=
      compareKeys_spec a (bubbleHead b l).value.1 (bubbleHead b l).value.2
    simp only [bubbleHead, Measured.bind, Measured.map, cost, count, List.length_cons]
    refine ⟨trivial, order.trans (perm.cons _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact le
    exact bound.trans (first _ h)

def passRule (pass : Pass α) (ok : Extracts pass) :
    Rule Compare (List α) (List α) List.length
  | [] => .pure (.done [])
  | x :: l =>
    let r := pass x l
    have len := (ok x l).2.1.length_eq
    have strict : r.value.2.length < (x :: l).length := by
      simp only [List.length_cons] at len ⊢
      unfold r
      omega
    ⟨.recur r.value.2 strict (fun ys => .pure (r.value.1 :: ys)), r.cost⟩

theorem passRule_spec (pass : Pass α) (ok : Extracts pass) (l : List α) :
    let r := solve (passRule pass ok) l
    r.cost = pairs l.length ∧ Ordered l r.value := by
  apply solve_rel (passRule pass ok) (fun xs z => z.cost = pairs xs.length ∧ Ordered xs z.value)
  intro xs
  cases xs with
  | nil =>
    simp only [passRule, Measured.pure, Plan.Preserves]
    exact ⟨by simp [pairs], .refl _, .nil⟩
  | cons x xs =>
    simp only [passRule, Plan.Preserves, Measured.pure]
    intro r hr
    obtain ⟨cost, perm, first⟩ := ok x xs
    have len := perm.length_eq
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    refine ⟨?_, (hr.2.cons first).perm perm⟩
    rw [cost, hr.1, len, List.length_cons, pairs_succ, Nat.add_zero]

def selectionSort (l : List α) := solve (passRule selectHead selectHead_spec) l
def bubbleSort (l : List α) := solve (passRule bubbleHead bubbleHead_spec) l

theorem selectionSort_spec (l : List α) :
    (selectionSort l).cost = pairs l.length ∧ Ordered l (selectionSort l).value :=
  passRule_spec _ selectHead_spec _

theorem bubbleSort_spec (l : List α) :
    (bubbleSort l).cost = pairs l.length ∧ Ordered l (bubbleSort l).value :=
  passRule_spec _ bubbleHead_spec _

theorem passes_agree (l : List α) :
    (selectionSort l).value = (mergeSort l).value ∧
      (bubbleSort l).value = (mergeSort l).value :=
  ⟨(selectionSort_spec l).2.unique (mergeSort_spec l).2,
    (bubbleSort_spec l).2.unique (mergeSort_spec l).2⟩

end Passes

end AlgorithmAnalysis.Ordering
