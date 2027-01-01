module
public import AlgorithmAnalysis.DataStructures.RangeSums
public import Mathlib.Data.Nat.Log

/-!
# Fenwick trees for signed sums

A level stores the odd one-based cells. The even cells form the Fenwick tree of
adjacent pair sums. This layout uses exactly one cell per input element, including
when the final pair is incomplete. The public operations use zero-based positions
and half-open intervals. Counts refer to arithmetic during construction, cell
reads during queries, and cell writes during updates.
-/

@[expose] public section
namespace AlgorithmAnalysis.Fenwick
open Measured Finset RangeSums

inductive Tree where
  | empty
  | level (odd : Array ℤ) (even : Tree)
  deriving Repr

inductive Addition where | pair
inductive Read where | cell
inductive Write where | cell

def pairs (x : ℕ → ℤ) (j : ℕ) : ℤ := x (2 * j) + x (2 * j + 1)

inductive Represents : Tree → ℕ → (ℕ → ℤ) → Prop
  | empty (x) : Represents .empty 0 x
  | level {n : ℕ} {odd : Array ℤ} {even : Tree} {x : ℕ → ℤ}
      (pos : 0 < n) (size : odd.size = (n + 1) / 2)
      (cells : ∀ j, j < (n + 1) / 2 → odd[j]? = some (x (2 * j)))
      (rest : Represents even (n / 2) (pairs x)) :
      Represents (.level odd even) n x

def cells : Tree → ℕ
  | .empty => 0
  | .level odd even => odd.size + cells even

def bits (n : ℕ) := if n = 0 then 0 else Nat.log 2 n + 1

def ones (n : ℕ) : ℕ :=
  if n = 0 then 0 else ones (n / 2) + n % 2
termination_by n
decreasing_by omega

@[simp] theorem ones_zero : ones 0 = 0 := by rw [ones]; rfl

theorem bits_step {n : ℕ} (hn : 0 < n) : bits n = bits (n / 2) + 1 := by
  by_cases h : n < 2
  · have : n = 1 := by omega
    subst n
    decide
  simp only [bits, ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n / 2 ≠ 0 by omega)]
  rw [Nat.log_of_one_lt_of_le (b := 2) (by decide) (show 2 ≤ n by omega)]

/-- Each pair is added once, before constructing the next level. -/
def buildFrom (n : ℕ) (x : ℕ → ℤ) : Measured Addition Tree :=
  if n = 0 then Measured.pure .empty else
    let odd := Array.ofFn (fun j : Fin ((n + 1) / 2) => x (2 * j.val))
    let packed := Array.ofFn (fun j : Fin (n / 2) => pairs x j.val)
    (pay Addition packed.size).bind fun _ =>
      (buildFrom (n / 2) (readArray packed)).map (.level odd)
termination_by n
decreasing_by omega

def build (a : Array ℤ) : Measured Addition Tree := buildFrom a.size (readArray a)

variable {t : Tree} {n : ℕ} {x : ℕ → ℤ}

theorem Represents.congr (ok : Represents t n x) {y : ℕ → ℤ}
    (h : ∀ i < n, x i = y i) : Represents t n y := by
  induction ok generalizing y with
  | empty => exact .empty _
  | level pos size eq _ ih =>
    refine .level pos size (fun j hj => (eq j hj).trans ?_) (ih ?_)
    · rw [h _ (by omega)]
    · intro j hj
      unfold pairs
      rw [h _ (by omega), h (2 * j + 1) (by omega)]

theorem Represents.storage (ok : Represents t n x) : cells t = n := by
  induction ok with
  | empty => rfl
  | level _ size _ _ ih => rw [cells, size, ih]; omega

theorem buildFrom_spec (n : ℕ) (x : ℕ → ℤ) :
    Represents (buildFrom n x).value n x ∧ (buildFrom n x).cost + ones n = n := by
  rw [buildFrom, ones]
  split
  · subst n
    exact ⟨.empty _, rfl⟩
  · let a := Array.ofFn (fun j : Fin (n / 2) => pairs x j.val)
    obtain ⟨rep, count⟩ := buildFrom_spec (n / 2) (readArray a)
    simp only [Measured.bind, Measured.map, pay, Array.size_ofFn]
    refine ⟨.level (by omega) Array.size_ofFn ?_ (rep.congr ?_), ?_⟩
    · intro j hj
      simp [hj]
    · intro j hj
      simp [readArray, a, hj]
    · change n / 2 + (buildFrom (n / 2) (readArray a)).cost + _ = n
      omega
termination_by n
decreasing_by omega

theorem build_spec (a : Array ℤ) :
    Represents (build a).value a.size (readArray a) ∧
    (build a).cost = a.size - ones a.size := by
  obtain ⟨ok, c⟩ := buildFrom_spec a.size (readArray a)
  exact ⟨ok, by unfold build; omega⟩

def prefixSum : Tree → ℕ → Measured Read ℤ
  | .empty, _ => Measured.pure 0
  | .level odd even, k =>
    if k = 0 then Measured.pure 0 else
      let base := prefixSum even (k / 2)
      if k % 2 = 0 then base else
        (tick Read (readArray odd (k / 2))).bind fun a => base.map (· + a)

def query (t : Tree) (l r : ℕ) : Measured Read ℤ :=
  (prefixSum t r).bind fun b => (prefixSum t l).map (b - ·)

theorem sum_pairs (x : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, pairs x i = ∑ i ∈ range (2 * k), x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ, pairs,
      Int.add_assoc]

theorem Represents.prefix_spec (ok : Represents t n x) {k : ℕ} (hk : k ≤ n) :
    (prefixSum t k).value = ∑ i ∈ range k, x i ∧
    (prefixSum t k).cost = ones k ∧ ones k ≤ bits n := by
  induction ok generalizing k with
  | empty =>
    obtain rfl : k = 0 := by omega
    simp [prefixSum, Measured.pure]
  | @level n odd even x pos size eq _ ih =>
    obtain ⟨v, c, b⟩ := ih (show k / 2 ≤ n / 2 by omega)
    rw [sum_pairs] at v
    rw [prefixSum, ones, bits_step pos]
    split
    · subst k
      simp [Measured.pure]
    · split
      · refine ⟨v.trans ?_, by rw [c]; omega, by omega⟩
        rw [show 2 * (k / 2) = k by omega]
      · simp only [Measured.bind, tick, Measured.map, readArray, eq (k / 2) (by omega),
          Option.getD_some, v]
        refine ⟨?_, by omega, by omega⟩
        conv => rhs; rw [show k = 2 * (k / 2) + 1 by omega, sum_range_succ]

theorem Represents.query_spec (ok : Represents t n x) {l r : ℕ}
    (hl : l ≤ r) (hr : r ≤ n) :
    (query t l r).value = ∑ i ∈ Ico l r, x i ∧
    (query t l r).cost = ones l + ones r ∧ (query t l r).cost ≤ 2 * bits n := by
  obtain ⟨a, ca, ba⟩ := ok.prefix_spec (hl.trans hr)
  obtain ⟨b, cb, bb⟩ := ok.prefix_spec hr
  simp only [query, Measured.bind, Measured.map, a, b, ca, cb, sum_Ico_eq_sub _ hl]
  exact ⟨trivial, Nat.add_comm _ _, by omega⟩

theorem pairs_bump (x : ℕ → ℤ) (i : ℕ) (δ : ℤ) :
    pairs (bump x i δ) = bump (pairs x) (i / 2) δ := by
  funext j
  simp only [pairs, bump]
  split_ifs <;> omega

def add : Tree → ℕ → ℤ → Measured Write Tree
  | .empty, _, _ => Measured.pure .empty
  | .level odd even, i, δ =>
    let j := i / 2
    let parent := add even j δ
    if i % 2 = 0 ∧ j < odd.size then
      (tick Write (odd.setIfInBounds j (readArray odd j + δ))).bind fun a =>
        parent.map (.level a)
    else parent.map (.level odd)

theorem Represents.add_spec (ok : Represents t n x) (i : ℕ) (δ : ℤ) :
    Represents (add t i δ).value n (bump x i δ) ∧
    (add t i δ).cost ≤ bits n ∧ (i = 0 → (add t i δ).cost = bits n) := by
  induction ok generalizing i with
  | empty => exact ⟨.empty _, Nat.le_refl _, fun _ => rfl⟩
  | @level n odd even x pos size eq _ ih =>
    obtain ⟨u, c, z⟩ := ih (i / 2)
    rw [← pairs_bump] at u
    simp only [add, bits_step pos]
    split
    · simp only [Measured.bind, tick, Measured.map]
      refine ⟨.level pos (by simp [size]) ?_ u, by omega, ?_⟩
      · intro j hj
        rw [Array.getElem?_setIfInBounds, bump]
        split_ifs <;> first | omega | simp [readArray, eq _ hj, show i / 2 = j by omega] | exact eq _ hj
      · intro h
        rw [z (by omega), Nat.add_comm]
    · simp only [Measured.map]
      refine ⟨.level pos size ?_ u, by omega, by omega⟩
      intro j hj
      rw [eq _ hj, bump, ite_eq_right (by omega)]

/-- Store difference cells in a Fenwick tree to allow queries between range additions. -/
def Pending (t : Tree) (n : ℕ) (x : ℕ → ℤ) :=
  ∃ d, Represents t (n + 1) d ∧ Effects d n x

def start (n : ℕ) := build (RangeSums.empty n)

theorem start_spec (n : ℕ) :
    Pending (start n).value n (fun _ => 0) ∧
    (start n).cost = n + 1 - ones (n + 1) := by
  obtain ⟨size, zero⟩ := empty_spec n
  obtain ⟨rep, c⟩ := build_spec (RangeSums.empty n)
  rw [size] at rep c
  exact ⟨⟨_, rep, zero⟩, c⟩

def rangeAdd (t : Tree) (l r : ℕ) (δ : ℤ) : Measured Write Tree :=
  (add t l δ).bind fun u => add u r (-δ)

theorem Pending.rangeAdd_spec (ok : Pending t n x) {l r : ℕ} (hl : l ≤ r) (δ : ℤ) :
    Pending (rangeAdd t l r δ).value n (increase x l r δ) ∧
    (rangeAdd t l r δ).cost ≤ 2 * bits (n + 1) := by
  obtain ⟨d, valid, effect⟩ := ok
  obtain ⟨v, cl, _⟩ := valid.add_spec l δ
  obtain ⟨u, cr, _⟩ := v.add_spec r (-δ)
  exact ⟨⟨_, u, effect.update hl δ⟩, by simp only [rangeAdd, Measured.bind]; omega⟩

def point (t : Tree) (k : ℕ) := prefixSum t (k + 1)

theorem Pending.point_spec (ok : Pending t n x) {k : ℕ} (hk : k < n) :
    (point t k).value = x k ∧ (point t k).cost = ones (k + 1) ∧
    (point t k).cost ≤ bits (n + 1) := by
  obtain ⟨d, valid, effect⟩ := ok
  obtain ⟨v, c, b⟩ := valid.prefix_spec (show k + 1 ≤ n + 1 by omega)
  exact ⟨v.trans (effect k hk), c, c.le.trans b⟩

end AlgorithmAnalysis.Fenwick
