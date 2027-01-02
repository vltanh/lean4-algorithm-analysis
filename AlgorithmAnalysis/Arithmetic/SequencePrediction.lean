module
public import AlgorithmAnalysis.Arithmetic.RecurrenceDiscovery
public import AlgorithmAnalysis.Arithmetic.MatrixPower
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Predicting later terms of a recurrent sequence

Chronological coefficients convert a discrepancy equation into a
recurrence on consecutive windows. For an order cap k and a shortest
fit of order L, a prefix of length n determines the whole continuation
when k + L ≤ n. Below this threshold every block of k + L − n further
terms is possible. A companion matrix evaluates a remote term.
-/

@[expose] public section
namespace AlgorithmAnalysis.SequencePrediction
open Measured Finset RecurrenceDiscovery
variable {K : Type} [Field K] {n k r : ℕ} {a b : ℕ → K} {c d : Rule K}

def coefficients (r : Rule K) (i : Fin r.order) := -r.coeff (r.order-i.val)

def Agrees (v : Fin k → K) (a : ℕ → K) (n : ℕ) : Prop :=
  ∀ t, t+k < n → a (t+k) = ∑ i, v i * a (t+i.val)

def Generates (v : Fin k → K) (a : ℕ → K) : Prop :=
  ∀ t, a (t+k) = ∑ i, v i * a (t+i.val)

theorem window (h : Proper c) (a : ℕ → K) (t : ℕ) :
    discrepancy c a (t+c.order) = a (t+c.order) - ∑ i, coefficients c i * a (t+i.val) := by
  have tail :
      ∑ i ∈ range c.order, c.coeff (i+1) * a (t+c.order-(i+1)) =
      ∑ i ∈ range (t+c.order), c.coeff (i+1) * a (t+c.order-(i+1)) := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range] at hi
    rw [h.high (i+1) (by omega), zero_mul]
  rw [discrepancy, sum_range_succ', ← tail, h.head, one_mul, Nat.sub_zero, add_comm,
    ← sum_range_reflect, ← Fin.sum_univ_eq_sum_range, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [coefficients, neg_mul, neg_neg]
  rw [show c.order - 1 - i.val + 1 = c.order - i.val by omega,
    show t+c.order-(c.order-i.val) = t+i.val by omega]

theorem agrees_iff (h : Proper c) : Fits c a n ↔ Agrees (coefficients c) a n := by
  constructor
  · intro hc t ht
    exact sub_eq_zero.mp ((window h a t).symm.trans (hc.zero _ (by omega) ht))
  · refine fun hc => ⟨h, fun t lo hi => ?_⟩
    have e : t-c.order+c.order = t := by omega
    have h' := window h a (t-c.order)
    rw [hc _ (by omega), sub_self, e] at h'
    exact h'

def rule (v : Fin k → K) : Rule K :=
  ⟨k, fun i => if hi : i = 0 then 1 else
    if h : i ≤ k then -v ⟨k-i,by omega⟩ else 0⟩

theorem proper (v : Fin k → K) : Proper (rule v) := by
  refine ⟨rfl, fun i hi => ?_⟩
  change k < i at hi
  simp [rule, hi.not_ge, show i ≠ 0 by omega]

theorem chronological (v : Fin k → K) : coefficients (rule v) = v := by
  change (fun i : Fin k => -(rule v).coeff (k-i.val)) = v
  funext i
  have lo : k-i.val ≠ 0 := by omega
  simp [rule, lo, show k-i.val ≤ k by omega, show k-(k-i.val) = i.val by omega]

theorem transfer (h : Fits c a n) (eq : ∀ i, i < n → a i = b i) : Fits c b n := by
  refine ⟨h.toProper, fun t lo hi => ?_⟩
  rw [← h.zero t lo hi]
  exact sum_congr rfl fun i _ => by rw [eq (t-i) (by omega)]

theorem determines (h : Fits c a n) (hd : ∀ t, Fits d a t) (le : c.order+d.order ≤ n) :
    ∀ t, Fits c a t := by
  intro t
  induction t with
  | zero => exact h.restrict (Nat.zero_le _)
  | succ t ih =>
    by_cases e : t < n
    · exact h.restrict e
    refine ⟨h.toProper, fun i lo hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · by_contra bad
      have := obstruction ih bad (hd _)
      omega
    · exact ih.zero i lo lt

def sample (a : ℕ → K) (n : ℕ) (i : Fin n) := a i.val

theorem sampled (a : ℕ → K) (i : ℕ) (hi : i < n) : extend (sample a n) i = a i := by
  simp [extend, sample, hi]

/-- Use the first window as initial conditions, then apply the given rule. -/
def continueWith (c : Rule K) (a : ℕ → K) (t : ℕ) : K :=
  if t < c.order then a t
  else ∑ i : Fin c.order, coefficients c i * continueWith c a (t - c.order + i.val)
termination_by t
decreasing_by omega

theorem generates_continuation (c : Rule K) (a : ℕ → K) :
    Generates (coefficients c) (continueWith c a) := by
  intro t
  rw [continueWith, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem continuation_matches (h : Fits c a n) :
    ∀ t, t < n → continueWith c a t = a t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases small : t < c.order
    · rw [continueWith, ite_eq_left small]
    have e : t - c.order + c.order = t := by omega
    have x := generates_continuation c a (t - c.order)
    have y := (agrees_iff h.toProper).mp h (t - c.order) (by omega)
    rw [e] at x y
    rw [x, y]
    exact sum_congr rfl fun i _ => by rw [ih _ (by omega) (by omega)]

/-- Every block of length r following the prefix occurs in some sequence
of order at most k. -/
def ArbitraryBlock (a : ℕ → K) (n k r : ℕ) : Prop :=
  ∀ b : ℕ → K, (∀ i, i < n → a i = b i) →
    ∃ (d : ℕ) (v : Fin d → K) (z : ℕ → K), d ≤ k ∧ Generates v z ∧
      ∀ i, i < n+r → z i = b i

theorem block_limit (fit : Fits c a n) (pos : 0 < r) (h : ArbitraryBlock a n k r) :
    n+r ≤ k + c.order := by
  by_contra! bad
  let t := max n (k+c.order)
  have tn : n ≤ t := le_max_left _ _
  have tk : k+c.order ≤ t := le_max_right _ _
  have tr : t < n+r := by
    unfold t
    omega
  let y := continueWith c a
  let b := fun i => if i = t then y i + 1 else y i
  have same (i : ℕ) (hi : i < t) : b i = y i := ite_eq_right hi.ne
  obtain ⟨d,v,z,dk,gen,pre⟩ := h b (fun i hi =>
    (continuation_matches fit i hi).symm.trans (same i (by omega)).symm)
  have before (i : ℕ) (hi : i < t) : y i = z i :=
    (same i hi).symm.trans (pre i (by omega)).symm
  have fy : Fits c y t := (agrees_iff fit.toProper).mpr
    (fun i _ => generates_continuation c a i)
  have fz (j) : Fits (rule v) z j := by
    rw [agrees_iff (proper v), chronological]
    exact fun i _ => gen i
  have agree := determines (transfer fy before) fz (show c.order+(rule v).order ≤ t by
    change c.order + d ≤ t
    omega)
  have e : t-c.order+c.order = t := by omega
  have xy := generates_continuation c a (t-c.order)
  change y _ = ∑ i, coefficients c i * y _ at xy
  have xz := (agrees_iff fit.toProper).mp (agree (t+1)) (t-c.order) (by omega)
  rw [e] at xy xz
  have equal : y t = z t := by
    rw [xy,xz]
    exact sum_congr rfl fun i _ => by rw [before _ (by omega)]
  have wrong := (pre t tr).symm.trans equal.symm
  simp [b] at wrong

variable [DecidableEq K]

/-- The order after one more sample never exceeds the larger of the
current order and its lower bound from a failed prediction. -/
theorem step_bound (a : ℕ → K) (n : ℕ) :
    (scan a (n+1)).value.rule.order ≤ width (scan a n).value.rule n := by
  rw [scan]
  simp only [Measured.bind, step]
  split
  · exact le_max_left _ _
  · simp [Measured.map, save, revise_order]

theorem arbitrary_block (h : (learn (sample a n)).value.order ≤ k)
    (limit : n+r ≤ k + (learn (sample a n)).value.order) :
    ArbitraryBlock a n k r := by
  intro b same
  obtain ⟨_,fit,least⟩ := learn_spec (sample a n)
  have eq : ∀ i, i < n → extend (sample a n) i = b i :=
    fun i hi => (sampled a i hi).trans (same i hi)
  have bound (t : ℕ) (lo : n ≤ t) (hi : t ≤ n+r) : (scan b t).value.rule.order ≤ k := by
    induction t, lo using Nat.le_induction with
    | base => exact (minimal (scan_valid b n) (transfer fit eq)).trans h
    | succ t lo ih =>
      have prev := ih (by omega)
      have atLeast := least _ (transfer ((scan_valid b t).fits.restrict lo)
        (fun i hi => (eq i hi).symm))
      apply (step_bound b t).trans
      unfold width
      omega
  exact ⟨_, _, _, bound _ (by omega) le_rfl, generates_continuation _ _,
    continuation_matches (scan_valid b (n+r)).fits⟩

/-- Exact length of an arbitrary continuation under an order cap. -/
theorem block_iff (h : (learn (sample a n)).value.order ≤ k) (pos : 0 < r) :
    ArbitraryBlock a n k r ↔ n+r ≤ k + (learn (sample a n)).value.order :=
  ⟨block_limit (transfer (learn_spec (sample a n)).2.1 (sampled a)) pos,
    arbitrary_block h⟩

theorem shortest (a : ℕ → K) (n : ℕ) :
    let c := (learn (sample a n)).value
    Agrees (coefficients c) a n ∧ ∀ k (v : Fin k → K), Agrees v a n → c.order ≤ k := by
  obtain ⟨_,h,least⟩ := learn_spec (sample a n)
  refine ⟨(agrees_iff h.toProper).mp (transfer h (sampled a)), fun k v hv => ?_⟩
  have hr : Fits (rule v) a n := (agrees_iff (proper v)).mpr (by rw [chronological]; exact hv)
  exact least _ (transfer hr fun i hi => (sampled a i hi).symm)

theorem identifies_at {v : Fin k → K} (hv : Generates v a)
    (enough : (learn (sample a n)).value.order + k ≤ n) :
    let c := (learn (sample a n)).value
    c.order ≤ k ∧ Generates (coefficients c) a := by
  have bound := (shortest a n).2 k v (fun t _ => hv t)
  have initial := transfer (learn_spec (sample a n)).2.1 (sampled a)
  have all (t) : Fits (rule v) a t := by
    rw [agrees_iff (proper v), chronological]
    exact fun j _ => hv j
  have forever := determines initial all enough
  refine ⟨bound, fun t => ?_⟩
  exact (agrees_iff initial.toProper).mp (forever _) t (Nat.lt_succ_self _)

theorem identifies {v : Fin k → K} (hv : Generates v a) (enough : 2*k ≤ n) :
    let c := (learn (sample a n)).value
    c.order ≤ k ∧ Generates (coefficients c) a := by
  have bound := (shortest a n).2 k v (fun t _ => hv t)
  exact identifies_at hv (by omega)

def evaluate (x : Fin n → K) (t : ℕ) : {k : ℕ} → (Fin k → K) → Measured MatrixPower.Scalar K
  | 0, _ => .pure 0
  | _+1, v => MatrixPower.term v (fun i => extend x i.val) t

omit [DecidableEq K] in
theorem evaluate_spec {v : Fin k → K} (hv : Generates v a) (le : k ≤ n) (t : ℕ) :
    let z := evaluate (sample a n) t v
    z.value = a t ∧ z.cost = k^3 * Power.products t + k := by
  cases k with
  | zero => simpa [evaluate, Measured.pure] using (hv t).symm
  | succ k =>
    have init : (fun i : Fin (k+1) => extend (sample a n) i.val) = MatrixPower.window a k 0 := by
      funext i
      rw [sampled a i.val (by omega)]
      simp [MatrixPower.window]
    simp only [evaluate, init]
    exact MatrixPower.term_spec (show MatrixPower.Recurs v a from hv) t

inductive Operation | discovery | multiplication

def predict (x : Fin n → K) (t : ℕ) :=
  ((learn x).reprice Operation 1).bind fun c =>
    (evaluate x t (coefficients c)).reprice Operation 1

theorem predict_at {v : Fin k → K} (hv : Generates v a)
    (enough : (learn (sample a n)).value.order + k ≤ n) (t : ℕ) :
    let c := (learn (sample a n)).value
    let z := predict (sample a n) t
    z.value = a t ∧ z.cost ≤ n*(n+2) + (c.order^3 * Power.products t + c.order) := by
  obtain ⟨_,h⟩ := identifies_at hv enough
  obtain ⟨ok,cost⟩ := evaluate_spec h (show _ ≤ n by omega) t
  simp only [predict, Measured.bind, reprice, one_mul, ok, cost, true_and]
  exact Nat.add_le_add (learn_cost (sample a n)).2 le_rfl

theorem predict_spec {v : Fin k → K} (hv : Generates v a) (enough : 2*k ≤ n) (t : ℕ) :
    let z := predict (sample a n) t
    z.value = a t ∧ z.cost ≤ n*(n+2) + (k^3 * Power.products t + k) := by
  have bound := (shortest a n).2 k v (fun j _ => hv j)
  obtain ⟨ok,cost⟩ := predict_at hv (show (learn (sample a n)).value.order+k ≤ n by omega) t
  exact ⟨ok, cost.trans (Nat.add_le_add le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound 3)) bound))⟩

end AlgorithmAnalysis.SequencePrediction
