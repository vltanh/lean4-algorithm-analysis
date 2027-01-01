module
public import AlgorithmAnalysis.Core.Aggregate
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Log

/-!
# Sparse tables for static ranges

Level `k` stores every block of length `2^k`. A query combines overlapping
blocks. Associativity preserves the left-to-right order and idempotence
absorbs the repeated overlap. Charges count binary combinations only.
-/
@[expose] public section
namespace AlgorithmAnalysis.SparseTable
open Windows Measured
variable {α : Type} (op : α → α → α)

def segment (xs : List α) (l r : ℕ) := reduce op ((xs.drop l).take (r-l))

theorem join [Std.Associative op] (xs : List α) {l m r : ℕ} (left : l ≤ m) (right : m ≤ r) :
    segment op xs l r = Option.merge op (segment op xs l m) (segment op xs m r) := by
  unfold segment
  rw [show r-l = m-l+(r-m) by omega, List.take_add, List.drop_drop,
    show l+(m-l) = m by omega, reduce_append]

theorem overlap [Std.Associative op] [Std.IdempotentOp op] (xs : List α)
    {l i j r : ℕ} (left : l ≤ i) (mid : i ≤ j) (right : j ≤ r) :
    Option.merge op (segment op xs l j) (segment op xs i r) = segment op xs l r := by
  rw [join op xs left mid, join op xs mid right, join op xs left (Nat.le_trans mid right),
    join op xs mid right, Std.Associative.assoc (op := Option.merge op),
    ← Std.Associative.assoc (op := Option.merge op) (segment op xs i j),
    Std.IdempotentOp.idempotent (op := Option.merge op)]

inductive Combine where | blocks

abbrev Rows (α : Type) := Array (Array (Option α))

def cell (rows : Rows α) (k i : ℕ) := ((rows[k]?.getD #[])[i]?).join

def nextRow (rows : Rows α) (n k : ℕ) : Measured Combine (Array (Option α)) :=
  let width := 2^k
  let count := n+1-2^(k+1)
  let row := Array.ofFn fun i : Fin count =>
    Option.merge op (cell rows k i) (cell rows k (i.val+width))
  ⟨row, count⟩

def layers (xs : Array α) : ℕ → Measured Combine (Rows α)
  | 0 => .pure #[xs.map some]
  | k+1 => (layers xs k).bind fun rows =>
      (nextRow op rows xs.size k).map (rows.push ·)

def charges (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => charges n k + (n+1-2^(k+1))

def Correct (xs : Array α) (rows : Rows α) (h : ℕ) :=
  rows.size = h+1 ∧ ∀ k ≤ h, ∀ i, i+2^k ≤ xs.size →
    cell rows k i = segment op xs.toList i (i+2^k)

theorem layers_spec [Std.Associative op] (xs : Array α) (h : ℕ) :
    let z := layers op xs h
    z.cost = charges xs.size h ∧ Correct op xs z.value h := by
  induction h with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    intro k hk i hi
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp only [layers, Measured.pure, cell, segment, Nat.pow_zero, Nat.add_sub_cancel_left,
      List.take_one, List.head?_drop, Array.getElem?_toList]
    have hi' : i < xs.size := hi
    simp [Array.getElem?_eq_getElem hi', reduce]
  | succ h ih =>
    obtain ⟨price, size, entries⟩ := ih
    rw [layers]
    dsimp only [Measured.bind, Measured.map]
    refine ⟨by rw [charges, price]; rfl, by rw [Array.size_push, size], ?_⟩
    intro k hk i hi
    unfold cell
    rw [Array.getElem?_push, size]
    split
    next eq =>
      subst k
      have dbl : 2^(h+1) = 2^h + 2^h := by rw [Nat.pow_succ]; omega
      simp only [Option.getD_some, nextRow, Array.getElem?_ofFn,
        dite_eq_left (show i < xs.size+1-2^(h+1) by omega), Option.join_some]
      have step : i + 2^h + 2^h ≤ xs.size := by rw [Nat.add_assoc, ← dbl]; exact hi
      rw [entries h (by omega) i (Nat.le_trans (Nat.le_add_right _ _) step),
        entries h (by omega) (i+2^h) step]
      rw [← join op xs.toList (l := i) (m := i+2^h) (r := i+2^h+2^h)
        (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      rw [show i+2^h+2^h = i + 2^(h+1) by omega]
    next ne => exact entries k (by omega) i hi

/-- Count stored entries, including the input row. -/
def cells (rows : Rows α) := (rows.toList.map Array.size).sum

theorem layers_cells (xs : Array α) (h : ℕ) :
    cells (layers op xs h).value = xs.size + charges xs.size h := by
  induction h with
  | zero => simp [cells, layers, Measured.pure, charges]
  | succ h ih =>
    unfold cells at ih ⊢
    rw [layers, charges]
    simp [Measured.map, Measured.bind, nextRow, ih, Nat.add_assoc]

theorem charges_formula (n h : ℕ) (le : h ≤ Nat.log 2 n) :
    charges n h + 2^(h+1) = h * (n+1) + 2 ∧ charges n h ≤ h*n := by
  induction h with
  | zero => simp [charges]
  | succ h ih =>
    obtain ⟨eq, bound⟩ := ih (by omega)
    have pos : n ≠ 0 := by
      intro z
      rw [z, Nat.log_of_lt (show 0 < 2 by decide)] at le
      omega
    have pow := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      (Nat.pow_log_le_self 2 pos)
    have one : 0 < 2^(h+1) := Nat.pow_pos (by decide)
    rw [charges, Nat.pow_succ 2 (h+1), Nat.succ_mul, Nat.succ_mul]
    omega

structure Table (op : α → α → α) where
  size : ℕ
  rows : Rows α

def build (xs : Array α) : Measured Combine (Table op) :=
  (layers op xs (Nat.log 2 xs.size)).map fun rows => ⟨xs.size, rows⟩

def Represents (t : Table op) (xs : Array α) :=
  t.size = xs.size ∧ Correct op xs t.rows (Nat.log 2 xs.size)

theorem build_spec [Std.Associative op] (xs : Array α) :
    let z := build op xs
    let h := Nat.log 2 xs.size
    Represents op z.value xs ∧ z.cost + 2^(h+1) = h*(xs.size+1)+2 ∧ z.cost ≤ h*xs.size := by
  obtain ⟨price, ok⟩ := layers_spec op xs (Nat.log 2 xs.size)
  refine ⟨⟨rfl, ok⟩, ?_⟩
  simp only [build, Measured.map, price]
  exact charges_formula _ _ (Nat.le_refl _)

theorem storage [Std.Associative op] (xs : Array α) :
    cells (build op xs).value.rows = xs.size + (build op xs).cost := by
  simp only [build, Measured.map, layers_cells, (layers_spec op xs _).1]

/-- Intersect `[l,r)` with the array. An empty interval gives `none`. -/
def Table.query {op : α → α → α} [Std.IdempotentOp op] (t : Table op) (l r : ℕ) : Measured Combine (Option α) :=
  let stop := min r t.size
  if l < stop then
    let k := Nat.log 2 (stop-l)
    tick Combine (Option.merge op (cell t.rows k l) (cell t.rows k (stop-2^k)))
  else .pure none

variable {op} {xs : Array α} {t : Table op}

theorem Represents.query_spec [Std.Associative op] [Std.IdempotentOp op]
    (ok : Represents op t xs) (l r : ℕ) :
    let z := t.query l r
    z.value = reduce op ((xs.toList.take r).drop l) ∧
      z.cost = if l < min r xs.size then 1 else 0 := by
  obtain ⟨size, _, entries⟩ := ok
  let stop := min r xs.size
  have clip : xs.toList.take r = xs.toList.take stop := by
    rw [show stop = min r xs.toList.length by simp [stop],
      ← List.take_take, List.take_length]
  rw [clip, List.drop_take]
  simp only [Table.query, size]
  split
  next h =>
    let k := Nat.log 2 (stop-l)
    have size' : stop ≤ xs.size := Nat.min_le_right _ _
    have fits : 2^k ≤ stop-l := Nat.pow_log_le_self 2 (by omega)
    have twice : stop-l < 2^k + 2^k := by
      simpa only [k, Nat.pow_succ, Nat.mul_two] using
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (stop-l)
    have hk : k ≤ Nat.log 2 xs.size := Nat.log_mono_right (by omega)
    refine ⟨?_, rfl⟩
    change Option.merge op (cell t.rows k l) (cell t.rows k (stop-2^k)) =
      segment op xs.toList l stop
    rw [entries k hk _ (by omega), entries k hk _ (by omega), Nat.sub_add_cancel (by omega)]
    apply overlap <;> omega
  next h =>
    have eq : stop-l = 0 := by omega
    simp [Measured.pure, eq, reduce]

theorem range_min [LinearOrder α] (a : Array α) (l r : ℕ) :
    ((build min a).value.query l r).value = ((a.toList.take r).drop l).min? :=
  ((build_spec min a).1.query_spec l r).1.trans (reduce_min _)

theorem range_max [LinearOrder α] (a : Array α) (l r : ℕ) :
    ((build max a).value.query l r).value = ((a.toList.take r).drop l).max? :=
  ((build_spec max a).1.query_spec l r).1.trans (reduce_max _)

end AlgorithmAnalysis.SparseTable
