module
public import AlgorithmAnalysis.Advanced.Freivalds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! Pairwise collision bounds suffice for chaining, the first level of
FKS, and the Count-Min error bound. Seeds are uniform. -/

@[expose] public section
namespace AlgorithmAnalysis.Hashing
open Finset

variable {K H B : Type} [Fintype K] [Fintype H] [Fintype B] [DecidableEq B]
variable (hash : H → K → B)

def Universal : Prop := ∀ x y, x ≠ y →
  Fintype.card B * (∑ h, if hash h x = hash h y then 1 else 0) ≤ Fintype.card H

/-- Extra mass in a query's bucket, excluding the query key. -/
def noise (w : K → ℕ) (q : K) (h : H) :=
  ∑ x, if hash h x = hash h q then w x else 0

theorem budget (u : Universal hash) (w : K → ℕ) (q : K) (absent : w q = 0) :
    Fintype.card B * (∑ h, noise hash w q h) ≤ Fintype.card H * ∑ x, w x := by
  unfold noise
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases e : x = q
  · simp [e, absent]
  · have b := Nat.mul_le_mul_right (w x) (u x q e)
    simpa only [mul_assoc, sum_mul, ite_mul, one_mul, zero_mul] using b

def probes (keys : Finset K) (q : K) (h : H) :=
  1 + ∑ x ∈ keys, if hash h x = hash h q then 1 else 0

theorem chaining (u : Universal hash) (keys : Finset K) (q : K) (absent : q ∉ keys) :
    Fintype.card B * (∑ h, probes hash keys q h) ≤
      Fintype.card H * (Fintype.card B + keys.card) := by
  classical
  let w : K → ℕ := fun x => if x ∈ keys then 1 else 0
  have b := budget hash u w q (by simp [w,absent])
  have v (h : H) : probes hash keys q h = 1 + noise hash w q h := by
    simp only [probes, noise, w, ← ite_and, and_comm (a := hash h _ = _)]
    simp [ite_and]
  rw [show ∑ x, w x = keys.card by simp [w]] at b
  simp only [v, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [mul_add, mul_add, mul_comm (Fintype.card B) (Fintype.card H)]
  exact Nat.add_le_add_left b _

/-- Each key is charged its own bucket size, so a bucket of size s
contributes s² to this first-level space cost. -/
def slots [DecidableEq K] (h : H) :=
  ∑ q, probes hash (univ.erase q) q h

theorem fks [DecidableEq K] (u : Universal hash) :
    Fintype.card B * (∑ h, slots hash h) ≤
      Fintype.card K * (Fintype.card H * (Fintype.card B + (Fintype.card K - 1))) := by
  unfold slots
  rw [sum_comm, mul_sum]
  have b := sum_le_sum (s := univ) fun q _ =>
    chaining hash u (univ.erase q) q (notMem_erase _ _)
  simpa [card_erase_of_mem] using b

/-- With width ≥ 2a, all r independent rows overestimate by more than
W/a with probability at most 2^(-r), where W is the mass of the other keys.
This is precisely the failure event of taking the minimum for r > 0. -/
theorem count_min (u : Universal hash) (w : K → ℕ) (q : K) (absent : w q = 0)
    (a r : ℕ) (width : 2*a ≤ Fintype.card B) :
    2^r * Trials.count (fun t : Fin r → H =>
      ∀ i, (∑ x, w x) < a * noise hash w q (t i)) ≤ Fintype.card (Fin r → H) := by
  classical
  let W := ∑ x, w x
  let bad := fun h => W < a * noise hash w q h
  apply Trials.amplify bad
  have step : (W+1) * Trials.count bad ≤ a * ∑ h, noise hash w q h := by
    unfold Trials.count
    rw [Fintype.card_subtype, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter, mul_sum]
    refine sum_le_sum fun h _ => ?_
    split
    · exact Nat.succ_le_of_lt (by assumption)
    · exact Nat.zero_le _
  have b := (Nat.mul_le_mul_right _ width).trans (budget hash u w q absent)
  have e : 2 * ((W+1) * Trials.count bad) ≤ Fintype.card H * W :=
    (Nat.mul_le_mul_left 2 step).trans (by simpa only [mul_assoc] using b)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos W)
  calc
    2 * Trials.count bad * (W+1) = 2 * ((W+1) * Trials.count bad) := by ring
    _ ≤ _ := e.trans (Nat.mul_le_mul_left _ (Nat.le_succ W))


variable [DecidableEq K] {r : ℕ}

def counters (t : Fin r → H) (w : K → ℕ) (i : Fin r) (b : B) :=
  ∑ x, if hash (t i) x = b then w x else 0

def add (t : Fin r → H) (c : Fin r → B → ℕ) (x : K) (d : ℕ) (i : Fin r) (b : B) :=
  c i b + if hash (t i) x = b then d else 0

omit [Fintype B] [Fintype H] in
theorem update (t : Fin r → H) (w : K → ℕ) (x : K) (d : ℕ) :
    add hash t (counters hash t w) x d =
      counters hash t (fun y => w y + if x = y then d else 0) := by
  funext i b
  have h (y : K) :
      (if hash (t i) y = b then w y + if x = y then d else 0 else 0) =
      (if hash (t i) y = b then w y else 0) +
      (if x = y then (if hash (t i) x = b then d else 0) else 0) := by
    by_cases e : x = y
    · subst y; simp; split <;> simp
    · simp [e]
  simp only [add,counters,h,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

def estimate (t : Fin r → H) (c : Fin r → B → ℕ) (q : K) (hr : 0 < r) :=
  univ.inf' ⟨⟨0,hr⟩,mem_univ _⟩ (fun i => c i (hash (t i) q))

def others (w : K → ℕ) (q x : K) := if x = q then 0 else w x

omit [Fintype B] [Fintype H] in
theorem row (t : Fin r → H) (w : K → ℕ) (q : K) (i : Fin r) :
    counters hash t w i (hash (t i) q) = w q + noise hash (others w q) q (t i) := by
  unfold counters noise
  rw [← add_sum_erase _ _ (mem_univ q), ← add_sum_erase _
    (fun x => if hash (t i) x = hash (t i) q then others w q x else 0) (mem_univ q)]
  simp only [ite_true,others,zero_add]
  exact congrArg (w q + ·) (sum_congr rfl fun x hx => by simp [ne_of_mem_erase hx])

theorem sketch (u : Universal hash) (w : K → ℕ) (q : K) (a : ℕ)
    (width : 2*a ≤ Fintype.card B) (hr : 0 < r) :
    Fintype.card (Fin r × B) = r * Fintype.card B ∧
    (∀ t, w q ≤ estimate hash t (counters hash t w) q hr) ∧
    2^r * Trials.count (fun t : Fin r → H =>
      (∑ x, others w q x) < a * (estimate hash t (counters hash t w) q hr - w q)) ≤
      Fintype.card (Fin r → H) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    apply le_inf'
    intro i _
    rw [row]
    omega
  · let bad (t : Fin r → H) := (∑ x, others w q x) <
      a * (estimate hash t (counters hash t w) q hr - w q)
    have e : bad = fun t => ∀ i, (∑ x, others w q x) <
        a * noise hash (others w q) q (t i) := by
      funext t
      apply propext
      unfold bad estimate
      constructor
      · intro h i
        have b := inf'_le (f := fun j => counters hash t w j (hash (t j) q)) (mem_univ i)
        rw [row] at b
        exact h.trans_le (Nat.mul_le_mul_left _ (by omega))
      · intro h
        obtain ⟨i,_,e⟩ := exists_mem_eq_inf' (s := univ)
          ⟨⟨0,hr⟩,mem_univ _⟩ (fun j => counters hash t w j (hash (t j) q))
        rw [e,row,Nat.add_sub_cancel_left]
        exact h i
    change 2^r * Trials.count bad ≤ _
    rw [e]
    exact count_min hash u _ q (by simp [others]) a r width

end AlgorithmAnalysis.Hashing
