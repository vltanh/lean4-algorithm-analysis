module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Eratosthenes with least factors and a segmented variant
A zero cell stands for the index itself. Candidate p visits multiples
of p starting at p², saving the smaller of the previous label and p.
Counts include repeated markings. The segmented routine takes a table
of primes through the square root of its last index.
-/
@[expose] public section
namespace AlgorithmAnalysis.Sieve
open Measured Finset

inductive Write | mark
abbrev Store := Array ℕ
def read (a : Store) (lo x : ℕ) :=
  let d := a[x-lo]?.getD 0
  if d = 0 then x else d

def stamp (a : Store) (lo x p : ℕ) := a.setIfInBounds (x-lo) (min p (read a lo x))

theorem stamp_spec {a : Store} {lo x y p : ℕ}
    (lx : lo ≤ x) (ly : lo ≤ y) (hy : y-lo < a.size) (hp : 0 < p) (hx : 0 < x) :
    read (stamp a lo x p) lo y = if x = y then min p (read a lo y) else read a lo y := by
  have pos : 0 < read a lo x := by simp only [read]; split <;> omega
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl]
    unfold stamp
    conv => lhs; unfold read
    simp only [Array.getElem?_setIfInBounds,ite_true,ite_eq_left hy,Option.getD_some]
    change (if min p (read a lo x) = 0 then x else min p (read a lo x)) = _
    rw [ite_eq_right (by omega)]
  · simp [read,stamp,h,show x-lo ≠ y-lo by omega]

def mark (lo p start : ℕ) (a : Store) : ℕ → Measured Write Store
  | 0 => .pure a
  | k+1 => (mark lo p start a k).bind fun b =>
      tick Write (stamp b lo (p*(start+k)) p)

open scoped Classical in
theorem mark_spec (a : Store) {lo p s : ℕ} (hp : 0 < p) (hs : p ≤ s)
    (base : lo ≤ p*s) (k : ℕ) :
    let z := mark lo p s a k
    z.value.size = a.size ∧ z.cost = k ∧
    ∀ y, lo ≤ y → y-lo < a.size →
    read z.value lo y = if (∃ j, s ≤ j ∧ j < s+k ∧ y = p*j)
      then min p (read a lo y) else read a lo y := by
  induction k with
  | zero =>
    simp only [mark,Measured.pure,Nat.add_zero]
    refine ⟨trivial,trivial,fun y _ _ => ?_⟩
    rw [ite_eq_right (by rintro ⟨j,a,b,_⟩; omega)]
  | succ k ih =>
    obtain ⟨sz,cost,good⟩ := ih
    simp only [mark,Measured.bind,tick,cost]
    refine ⟨by simp [stamp,sz],trivial,fun y ly hy => ?_⟩
    rw [stamp_spec (base.trans (Nat.mul_le_mul_left p (by omega))) ly (by rwa [sz]) hp
      (Nat.mul_pos hp (by omega)),good y ly hy]
    have iff : (∃ j, s ≤ j ∧ j < s+(k+1) ∧ y = p*j) ↔
        p*(s+k) = y ∨ (∃ j, s ≤ j ∧ j < s+k ∧ y = p*j) := by
      constructor
      · rintro ⟨j,h,h',e⟩
        by_cases eq : j = s+k
        · left; rw [← eq,e]
        · exact .inr ⟨j,h,by omega,e⟩
      · rintro (e|⟨j,h,h',e⟩)
        · exact ⟨s+k,by omega,by omega,e.symm⟩
        · exact ⟨j,h,by omega,e⟩
    simp only [iff]
    by_cases h : p*(s+k) = y
    · simp only [h,ite_true,true_or]
      split <;> omega
    · simp [h]

def first (lo p : ℕ) := max p ((lo+p-1)/p)
def writes (lo hi p : ℕ) := hi/p+1-first lo p
def Valid (lo hi p : ℕ) (a : Store) :=
  a.size = hi+1-lo ∧ ∀ x, lo ≤ x → x ≤ hi → 2 ≤ x →
    read a lo x = if x.minFac < p then x.minFac else x

open scoped Classical in
theorem advance {lo hi p : ℕ} {a : Store} (ok : Valid lo hi p a) (hp : 2 ≤ p) :
    Valid lo hi (p+1) (mark lo p (first lo p) a (writes lo hi p)).value ∧
    (mark lo p (first lo p) a (writes lo hi p)).cost = writes lo hi p := by
  have pos : 0 < p := by omega
  have base : lo ≤ p*first lo p := by
    have h := Nat.mod_add_div (lo+p-1) p
    have w := Nat.mod_lt (lo+p-1) pos
    exact le_trans (by omega : lo ≤ p*((lo+p-1)/p)) (Nat.mul_le_mul_left p (le_max_right _ _))
  obtain ⟨sz,cost,rule⟩ := mark_spec (s := first lo p) a pos (le_max_left p ((lo+p-1)/p)) base (writes lo hi p)
  refine ⟨⟨sz.trans ok.1,fun x lx hx tx => ?_⟩,cost⟩
  rw [rule x lx (by rw [ok.1]; omega),ok.2 x lx hx tx]
  split
  next hit =>
    obtain ⟨j,hj,_,eq⟩ := hit
    have le := Nat.minFac_le_of_dvd hp (show p ∣ x from ⟨j,eq⟩)
    have lt := Nat.minFac_le (show 0 < x by omega)
    split_ifs <;> omega
  next miss =>
    split_ifs <;> try omega
    have eq : x.minFac = p := by omega
    by_cases pri : x.Prime
    · rw [pri.minFac_eq]
    exfalso
    have sq := Nat.minFac_sq_le_self (show 0 < x by omega) pri
    rw [eq,pow_two] at sq
    have dvd := Nat.minFac_dvd x
    rw [eq] at dvd
    obtain ⟨j,ej⟩ := dvd
    have sj : p ≤ j := Nat.le_of_mul_le_mul_left (by rwa [← ej]) pos
    have ceil : (lo+p-1)/p ≤ j := by
      have v := Nat.div_mul_le_self (lo+p-1) p
      by_contra! h
      have w := Nat.mul_le_mul_right p (show j+1 ≤ (lo+p-1)/p by omega)
      rw [Nat.succ_mul,Nat.mul_comm j p,← ej] at w
      omega
    have uj := (Nat.le_div_iff_mul_le pos).mpr (show j*p ≤ hi by rw [Nat.mul_comm,← ej]; exact hx)
    exact miss ⟨j,max_le sj ceil,by unfold writes; omega,ej⟩

def pass (lo hi : ℕ) (test : Store → ℕ → Bool) : ℕ → Measured Write Store
  | 0 => .pure (Array.replicate (hi+1-lo) 0)
  | k+1 =>
    (pass lo hi test k).bind fun a =>
      let p := k+2
      if test a p then mark lo p (first lo p) a (writes lo hi p) else .pure a

def charge (lo hi : ℕ) (p : ℕ) := if p.Prime then writes lo hi p else 0

theorem pass_spec (lo hi k : ℕ) (test : Store → ℕ → Bool)
    (good : ∀ p, 2 ≤ p → p < k+2 → ∀ a, Valid lo hi p a → (test a p = true ↔ p.Prime)) :
    Valid lo hi (k+2) (pass lo hi test k).value ∧
    (pass lo hi test k).cost = ∑ p ∈ Ico 2 (k+2), charge lo hi p := by
  induction k with
  | zero =>
    refine ⟨⟨by simp [pass,Measured.pure],fun x l u t => ?_⟩,by simp [pass,Measured.pure]⟩
    have := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
    simp [read,pass,Measured.pure,show x-lo < hi+1-lo by omega,show ¬x.minFac < 2 by omega]
  | succ k ih =>
    obtain ⟨ok,c⟩ := ih (fun p h hp => good p h (by omega))
    have t := good (k+2) (by omega) (by omega) _ ok
    rw [pass,show k+1+2=k+2+1 by omega, sum_Ico_succ_top (by omega)]
    simp only [Measured.bind,c]
    split
    next hit =>
      have pr := t.mp hit
      obtain ⟨a,b⟩ := advance ok (by omega)
      exact ⟨a,by rw [b,charge,ite_eq_left pr]⟩
    next miss =>
      have np := mt t.mpr miss
      refine ⟨⟨ok.1,fun x l u tx => ?_⟩,by simp [Measured.pure,charge,np]⟩
      have ne : x.minFac ≠ k+2 := fun h => np (h ▸ Nat.minFac_prime (show x ≠ 1 by omega))
      change read (pass lo hi test k).value lo x = _
      rw [ok.2 x l u tx]
      split_ifs <;> omega

/-- Test candidates using previously marked cells. -/
def build (hi : ℕ) := pass 0 hi (fun a p => decide (read a 0 p = p)) (hi.sqrt-1)

theorem build_spec (hi : ℕ) :
    (∀ x, 2 ≤ x → x ≤ hi → read (build hi).value 0 x = x.minFac) ∧
    (build hi).cost = ∑ p ∈ Ico 2 (hi.sqrt-1+2), charge 0 hi p := by
  have ⟨ok,c⟩ := pass_spec 0 hi (hi.sqrt-1) (fun a p => decide (read a 0 p = p)) (by
    intro p hp up a v
    have := Nat.sqrt_le_self hi
    rw [decide_eq_true_eq,v.2 p (by omega) (by omega) hp]
    constructor
    · intro h
      have le := Nat.minFac_le (show 0 < p by omega)
      have eq : p.minFac = p := by split at h <;> omega
      exact eq ▸ Nat.minFac_prime (show p ≠ 1 by omega)
    · intro pr; simp [pr.minFac_eq])
  refine ⟨fun x tx hx => ?_,c⟩
  rw [build,ok.2 x (by omega) hx tx]
  split
  · rfl
  next h =>
    by_cases pr : x.Prime
    · exact pr.minFac_eq.symm
    have sq := Nat.minFac_sq_le_self (show 0 < x by omega) pr
    rw [pow_two] at sq
    have lt : hi < x.minFac * x.minFac := by
      apply Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt hi)
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

def segment (lo hi k : ℕ) (primes : ℕ → Bool) :=
  pass lo hi (fun _ p => primes p) k

theorem segment_spec (lo hi k : ℕ) (limit : hi < (k+2)^2)
    (primes : ℕ → Bool) (ok : ∀ p, 2 ≤ p → p < k+2 → (primes p = true ↔ p.Prime)) :
    let z := segment lo hi k primes
    z.value.size = hi+1-lo ∧
    (∀ x, lo ≤ x → x ≤ hi → 2 ≤ x → read z.value lo x = x.minFac) ∧
    z.cost = ∑ p ∈ Ico 2 (k+2), charge lo hi p := by
  obtain ⟨v,c⟩ := pass_spec lo hi k (fun _ p => primes p) (fun p h u _ _ => ok p h u)
  refine ⟨v.1,fun x l u t => ?_,c⟩
  unfold segment
  rw [v.2 x l u t]
  split
  · rfl
  next h =>
    by_cases pr : x.Prime
    · exact pr.minFac_eq.symm
    have sq := Nat.minFac_sq_le_self (show 0 < x by omega) pr
    have := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 2
    omega

end AlgorithmAnalysis.Sieve
