module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Static range sums and batched range additions

The prefix table has a leading zero. A difference array contains a trailing
sentinel so that an update ending at the array length writes the same number
of cells as an interior update. A scan recovers all the accumulated increments.
-/

@[expose] public section
namespace AlgorithmAnalysis.RangeSums
open Finset Measured

inductive Addition where | add
inductive Read where | cell
inductive Write where | cell

def readArray (a : Array ℤ) (i : ℕ) := a[i]?.getD 0
def bump (x : ℕ → ℤ) (i : ℕ) (δ : ℤ) (j : ℕ) := if i = j then x j + δ else x j

def scan (x : ℕ → ℤ) : ℕ → Measured Addition (Array ℤ)
  | 0 => Measured.pure #[0]
  | k + 1 => (scan x k).bind fun a => tick Addition (a.push (readArray a k + x k))

def build (a : Array ℤ) := scan (readArray a) a.size

def Table (b : Array ℤ) (x : ℕ → ℤ) (n : ℕ) :=
  b.size = n + 1 ∧ ∀ k ≤ n, readArray b k = ∑ i ∈ range k, x i

theorem scan_spec (x : ℕ → ℤ) (n : ℕ) :
    Table (scan x n).value x n ∧ (scan x n).cost = n := by
  induction n with
  | zero => simp [Table, scan, Measured.pure, readArray]
  | succ n ih =>
    obtain ⟨⟨size, ok⟩, cost⟩ := ih
    simp only [scan, Measured.bind, tick, cost]
    refine ⟨⟨by simp [size], ?_⟩, trivial⟩
    intro k hk
    rw [ok n le_rfl]
    by_cases h : k = n + 1
    · subst k
      simp only [readArray, Array.getElem?_push, size, ite_true, Option.getD_some, sum_range_succ]
    · simpa [readArray, Array.getElem?_push, size, h] using ok k (by omega)

theorem build_spec (a : Array ℤ) :
    Table (build a).value (readArray a) a.size ∧ (build a).cost = a.size :=
  scan_spec _ _

def query (b : Array ℤ) (l r : ℕ) : Measured Read ℤ :=
  (tick Read (readArray b r)).bind fun u => tick Read (u - readArray b l)

theorem Table.query_spec {b : Array ℤ} {x : ℕ → ℤ} {n l r : ℕ}
    (ok : Table b x n) (hl : l ≤ r) (hr : r ≤ n) :
    (query b l r).value = ∑ i ∈ Ico l r, x i ∧ (query b l r).cost = 2 := by
  simp [query, Measured.bind, tick, ok.2 r hr, ok.2 l (hl.trans hr), sum_Ico_eq_sub _ hl]

def Effects (d : ℕ → ℤ) (n : ℕ) (x : ℕ → ℤ) :=
  ∀ k < n, (∑ i ∈ range (k + 1), d i) = x k

def increase (x : ℕ → ℤ) (l r : ℕ) (δ : ℤ) (k : ℕ) : ℤ :=
  if l ≤ k ∧ k < r then x k + δ else x k

theorem sum_bump (d : ℕ → ℤ) (i : ℕ) (δ : ℤ) (k : ℕ) :
    ∑ j ∈ range k, bump d i δ j =
      (∑ j ∈ range k, d j) + (if i < k then δ else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, bump]
    split_ifs <;> omega

theorem Effects.update {d x : ℕ → ℤ} {n l r : ℕ} (ok : Effects d n x) (hl : l ≤ r) (δ : ℤ) :
    Effects (bump (bump d l δ) r (-δ)) n (increase x l r δ) := by
  intro k hk
  rw [sum_bump, sum_bump, ok k hk, increase]
  split_ifs <;> omega

def Difference (a : Array ℤ) (n : ℕ) (x : ℕ → ℤ) :=
  a.size = n + 1 ∧ Effects (readArray a) n x

def empty (n : ℕ) := Array.replicate (n + 1) (0 : ℤ)

theorem empty_spec (n : ℕ) : Difference (empty n) n (fun _ => 0) := by
  refine ⟨Array.size_replicate, ?_⟩
  intro k _
  apply Finset.sum_eq_zero
  intro i _
  simp [readArray, empty, Array.getElem?_replicate]
  split <;> rfl

def increment (a : Array ℤ) (i : ℕ) (δ : ℤ) : Measured Write (Array ℤ) :=
  tick Write (a.setIfInBounds i (readArray a i + δ))

theorem increment_spec (a : Array ℤ) {i : ℕ} (hi : i < a.size) (δ : ℤ) :
    readArray (increment a i δ).value = bump (readArray a) i δ := by
  funext j
  by_cases h : i = j
  · subst j
    simp [readArray, increment, tick, bump, hi]
  · simp [readArray, increment, tick, bump, h]

def rangeAdd (a : Array ℤ) (l r : ℕ) (δ : ℤ) : Measured Write (Array ℤ) :=
  (increment a l δ).bind fun b => increment b r (-δ)

variable {a : Array ℤ} {x : ℕ → ℤ} {n : ℕ}

theorem Difference.rangeAdd_spec (ok : Difference a n x) {l r : ℕ}
    (hl : l ≤ r) (hr : r ≤ n) (δ : ℤ) :
    Difference (rangeAdd a l r δ).value n (increase x l r δ) ∧
    (rangeAdd a l r δ).cost = 2 := by
  obtain ⟨size, valid⟩ := ok
  refine ⟨⟨by simp [rangeAdd, Measured.bind, increment, tick, size], ?_⟩, rfl⟩
  have hr' : r < (increment a l δ).value.size := by simp [increment, tick, size, hr]
  change Effects (readArray (increment (increment a l δ).value r (-δ)).value) n _
  rw [increment_spec _ hr', increment_spec a (by omega)]
  exact valid.update hl δ

/-- Cell `k + 1` is the total increment at position `k`. -/
def recover (a : Array ℤ) := scan (readArray a) (a.size - 1)

theorem Difference.recover_spec (ok : Difference a n x) :
    (∀ k < n, readArray (recover a).value (k + 1) = x k) ∧ (recover a).cost = n := by
  obtain ⟨size, valid⟩ := ok
  simp only [recover, size, Nat.add_sub_cancel]
  obtain ⟨⟨_, table⟩, c⟩ := scan_spec (readArray a) n
  exact ⟨fun k hk => (table (k + 1) hk).trans (valid k hk), c⟩

end AlgorithmAnalysis.RangeSums
