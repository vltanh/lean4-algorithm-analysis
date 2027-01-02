module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Berlekamp–Massey for finite sequences

Write a recurrence as a coefficient function with constant term one.
Convolution with the data gives its discrepancies. The last increase in
order records a failed prediction. Commuting two convolutions turns that
failure into a lower bound on the order of any competing recurrence.
-/

@[expose] public section
namespace AlgorithmAnalysis.RecurrenceDiscovery
open Finset Measured
variable {K : Type} [Field K] {a : ℕ → K} {n m k : ℕ}

structure Rule (K : Type) where
  order : ℕ
  coeff : ℕ → K

variable {c d : Rule K}

def discrepancy (c : Rule K) (a : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n+1), c.coeff i * a (n-i)

structure Proper (c : Rule K) : Prop where
  head : c.coeff 0 = 1
  high : ∀ i, c.order < i → c.coeff i = 0

structure Fits (c : Rule K) (a : ℕ → K) (n : ℕ) : Prop extends Proper c where
  zero : ∀ t, c.order ≤ t → t < n → discrepancy c a t = 0

theorem Fits.restrict (h : Fits c a n) (le : m ≤ n) : Fits c a m :=
  ⟨h.toProper, fun t ht lt => h.zero t ht (lt.trans_le le)⟩

/-- Enlarge the inner range to a square and keep the triangular support. -/
theorem triangle (c d : Rule K) (a : ℕ → K) (n : ℕ) :
    discrepancy c (discrepancy d a) n =
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      if i+j ≤ n then c.coeff i * (d.coeff j * a (n-(i+j))) else 0 := by
  unfold discrepancy
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  apply sum_subset_zero_on_sdiff (range_mono (by omega))
  · intro j hj
    simp only [mem_sdiff, mem_range] at hj
    rw [ite_eq_right (by omega)]
  · intro j hj
    rw [mem_range] at hi hj
    rw [ite_eq_left (by omega), Nat.sub_sub]

theorem exchange (c d : Rule K) (a : ℕ → K) (n : ℕ) :
    discrepancy c (discrepancy d a) n = discrepancy d (discrepancy c a) n := by
  rw [triangle, triangle, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm j i, mul_left_comm]

theorem last (hc : Proper c) (hd : Fits d a n) (le : c.order+d.order ≤ n) :
    discrepancy c (discrepancy d a) n = discrepancy d a n := by
  rw [discrepancy, sum_eq_single 0]
  · rw [hc.head, one_mul, Nat.sub_zero]
  · intro i hi ne
    by_cases e : c.order < i
    · rw [hc.high i e, zero_mul]
    rw [mem_range] at hi
    rw [hd.zero (n-i) (by omega) (by omega), mul_zero]
  · simp

/-- A failed prediction at `n` forces a competitor that succeeds there
to have order at least `n+1-c.order`. -/
theorem obstruction (hc : Fits c a n) (bad : discrepancy c a n ≠ 0)
    (hd : Fits d a (n+1)) : n+1 ≤ c.order+d.order := by
  by_contra! h
  apply bad
  rw [← last hd.toProper hc (by omega), exchange,
    last hc.toProper (hd.restrict (by omega : n ≤ n+1)) (by omega)]
  exact hd.zero _ (by omega) (by omega)

structure Failure (K : Type) where
  pos : ℕ
  rule : Rule K
  error : K

structure State (K : Type) where
  rule : Rule K
  backup : Option (Failure K)

structure Useful (a : ℕ → K) (n k : ℕ) (b : Failure K) : Prop where
  earlier : b.pos < n
  orders : b.rule.order + k = b.pos+1
  fits : Fits b.rule a b.pos
  observed : discrepancy b.rule a b.pos = b.error
  bad : b.error ≠ 0

def Record (a : ℕ → K) (n k : ℕ) (backup : Option (Failure K)) : Prop :=
  match backup with
  | none => k = 0
  | some b => Useful a n k b

structure Valid (a : ℕ → K) (n : ℕ) (s : State K) : Prop where
  bound : s.rule.order ≤ n
  fits : Fits s.rule a n
  history : Record a n s.rule.order s.backup

variable {s : State K}

theorem minimal (h : Valid a n s) (hd : Fits d a n) : s.rule.order ≤ d.order := by
  have r := h.history
  cases e : s.backup with
  | none => rw [e] at r; exact le_of_eq_of_le r (Nat.zero_le _)
  | some b =>
    rw [e] at r
    change Useful a n s.rule.order b at r
    have bound := obstruction r.fits (r.observed ▸ r.bad) (hd.restrict r.earlier)
    have := r.orders
    omega

def shift (c : Rule K) (delay i : ℕ) : K :=
  if delay ≤ i then c.coeff (i-delay) else 0

theorem shift_sum (c : Rule K) (a : ℕ → K) (le : m ≤ n) :
    ∑ i ∈ range (n+1), shift c m i * a (n-i) = discrepancy c a (n-m) := by
  induction m generalizing n with
  | zero => simp [shift, discrepancy]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_range_succ']
      simpa [shift, Nat.succ_sub_succ] using ih (n := n) (by omega)

def correct (c : Rule K) (b : Failure K) (delay : ℕ) (error : K) (i : ℕ) :=
  c.coeff i - error / b.error * shift b.rule delay i

theorem correction (c : Rule K) (b : Failure K) (a : ℕ → K) (error : K) (le : m ≤ n) :
    discrepancy ⟨k, correct c b m error⟩ a n =
    discrepancy c a n - error / b.error * discrepancy b.rule a (n-m) := by
  rw [← shift_sum _ _ le]
  simp only [discrepancy, correct, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]

/-- Increasing the order only when necessary keeps the saved failure useful. -/
def width (c : Rule K) (n : ℕ) := max c.order (n+1-c.order)

theorem repair {b : Failure K} (h : Fits c a n) (hb : Useful a n c.order b) :
    Fits ⟨width c n, correct c b (n-b.pos) (discrepancy c a n)⟩ a (n+1) := by
  have ord := hb.orders
  have old := hb.earlier
  have delay : 0 < n-b.pos := by omega
  have le : b.rule.order+(n-b.pos) ≤ width c n := by unfold width; omega
  constructor
  · constructor
    · simp [correct, shift, h.head, delay.ne']
    · intro i hi
      change width c n < i at hi
      have lt : c.order < i := (le_max_left _ _).trans_lt hi
      have gt : b.rule.order < i-(n-b.pos) := by omega
      simp [correct, shift, h.high i lt, hb.fits.high _ gt]
  · intro t hlo hhi
    change width c n ≤ t at hlo
    rw [correction _ _ _ _ (by omega)]
    by_cases e : t = n
    · subst t
      rw [show n-(n-b.pos) = b.pos by omega, hb.observed, div_mul_cancel₀ _ hb.bad, sub_self]
    · rw [h.zero t ((le_max_left _ _).trans hlo) (by omega),
        hb.fits.zero _ (by omega) (by omega), mul_zero, sub_zero]

inductive Work | product | write

def extend (x : Fin n → K) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

/-- Cache the coefficient vector so a later discrepancy reads stored entries. -/
def store (k : ℕ) (coeff : ℕ → K) : Measured Work (Rule K) :=
  (materialize Work fun i : Fin (k+1) => coeff i).map fun v => ⟨k, extend v⟩

theorem store_value (h : Proper c) : (store c.order c.coeff).value = c := by
  cases c with
  | mk k v =>
    simp only [store, Measured.map, materialize_exact, Rule.mk.injEq, true_and]
    funext i
    unfold extend
    split
    · exact cache_at _ _
    · exact (h.high i (by simp; omega)).symm

def revise (s : State K) (n : ℕ) (error : K) : Measured Work (Rule K) :=
  let k := width s.rule n
  match s.backup with
  | none => .pure ⟨k, s.rule.coeff⟩
  | some b => store k (correct s.rule b (n-b.pos) error)

@[simp] theorem revise_order (s : State K) (n : ℕ) (e : K) :
    (revise s n e).value.order = width s.rule n := by
  cases h : s.backup <;> simp [revise, h, Measured.pure, store, Measured.map]

theorem revise_fits (h : Valid a n s) :
    Fits (revise s n (discrepancy s.rule a n)).value a (n+1) := by
  have r := h.history
  cases e : s.backup with
  | none =>
    rw [e] at r
    change s.rule.order = 0 at r
    simp only [revise, e, Measured.pure, width, r, Nat.sub_zero, max_eq_right (Nat.zero_le _)]
    refine ⟨⟨h.fits.head, fun i hi => h.fits.high i ?_⟩, fun i hi lt => ?_⟩
    · change n+1 < i at hi
      omega
    · change n+1 ≤ i at hi
      omega
  | some b =>
    rw [e] at r
    have fixed := repair h.fits (show Useful a n s.rule.order b from r)
    simp only [revise, e]
    rw [store_value fixed.toProper]
    exact fixed

theorem Record.next {b : Option (Failure K)} (h : Record a n k b) : Record a (n+1) k b := by
  cases b with
  | none => exact h
  | some b =>
    change Useful a n k b at h
    exact { h with earlier := h.earlier.trans (Nat.lt_succ_self _) : Useful a (n+1) k b }

def save (s : State K) (n : ℕ) (error : K) (r : Rule K) : State K :=
  ⟨r, if s.rule.order < r.order then some ⟨n,s.rule,error⟩ else s.backup⟩

theorem preserve (h : Valid a n s) (bad : discrepancy s.rule a n ≠ 0) :
    Valid a (n+1) (save s n (discrepancy s.rule a n)
      (revise s n (discrepancy s.rule a n)).value) := by
  have le := h.bound
  constructor
  · simp only [save, revise_order, width]
    omega
  · exact revise_fits h
  · simp only [save, revise_order]
    split
    next lt =>
      exact ⟨Nat.lt_succ_self n, by simp only [width]; unfold width at lt; omega,
        h.fits, rfl, bad⟩
    next ge =>
      rw [show width s.rule n = s.rule.order by unfold width at *; omega]
      exact h.history.next

variable [DecidableEq K]

def step (a : ℕ → K) (n : ℕ) (s : State K) : Measured Work (State K) :=
  (⟨discrepancy s.rule a n,n+1⟩ : Measured Work K).bind fun error =>
    if error = 0 then .pure s else (revise s n error).map (save s n error)

theorem step_valid (h : Valid a n s) : Valid a (n+1) (step a n s).value := by
  simp only [step, Measured.bind]
  split
  next ok =>
    refine ⟨h.bound.trans (Nat.le_succ _), ⟨h.fits.toProper, ?_⟩, h.history.next⟩
    intro t lo hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact ok
    · exact h.fits.zero t lo lt
  next bad => exact preserve h bad

theorem step_cost (h : Valid a n s) :
    n+1 ≤ (step a n s).cost ∧ (step a n s).cost ≤ 2*n+3 := by
  have := h.bound
  simp only [step, Measured.bind]
  split
  · simp only [Measured.pure]; omega
  · cases e : s.backup <;>
      simp only [Measured.map, revise, e, Measured.pure, store, materialize_exact, width] <;>
      omega

def start (K : Type) [Field K] : State K := ⟨⟨0, fun i => if i = 0 then 1 else 0⟩,none⟩

def scan (a : ℕ → K) : ℕ → Measured Work (State K)
  | 0 => .pure (start K)
  | n+1 => (scan a n).bind (step a n)

theorem scan_valid (a : ℕ → K) (n : ℕ) : Valid a n (scan a n).value := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _, ⟨⟨rfl,?_⟩, fun i _ hi => (Nat.not_lt_zero i hi).elim⟩, ?_⟩
    · intro i hi
      change 0 < i at hi
      exact ite_eq_right hi.ne'
    · exact rfl
  | succ n ih => exact step_valid ih

theorem scan_cost (a : ℕ → K) (n : ℕ) :
    n*(n+1)/2 ≤ (scan a n).cost ∧ (scan a n).cost ≤ n*(n+2) := by
  induction n with
  | zero => simp [scan, Measured.pure]
  | succ n ih =>
    have := step_cost (scan_valid a n)
    rw [scan]
    simp only [Measured.bind]
    rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring,
      show (n+1)*(n+1+2) = n*(n+2)+(2*n+3) by ring]
    omega

def learn (x : Fin n → K) : Measured Work (Rule K) := (scan (extend x) n).map State.rule

theorem learn_spec (x : Fin n → K) :
    let c := (learn x).value
    c.order ≤ n ∧ Fits c (extend x) n ∧ ∀ d, Fits d (extend x) n → c.order ≤ d.order :=
  let h := scan_valid (extend x) n
  ⟨h.bound, h.fits, fun _ hd => minimal h hd⟩

theorem learn_cost (x : Fin n → K) :
    n*(n+1)/2 ≤ (learn x).cost ∧ (learn x).cost ≤ n*(n+2) :=
  scan_cost (extend x) n

end AlgorithmAnalysis.RecurrenceDiscovery
