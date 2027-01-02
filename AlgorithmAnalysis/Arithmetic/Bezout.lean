module
public import AlgorithmAnalysis.Arithmetic.Euclid
import Mathlib.Tactic.Ring

/-!
# Extended Euclid and linear equations

A quotient and remainder come from the same division. The counter follows
Euclid exactly. The final divisibility check, scaling and normalization in
the solvers are separate from this division count.
-/
@[expose] public section
namespace AlgorithmAnalysis.Bezout
open Euclid

structure Result where
  g : ℕ
  x : ℤ
  y : ℤ
  deriving Repr

def extended (a b : ℕ) : Measured Division Result :=
  if h : b = 0 then .pure ⟨a, 1, 0⟩
  else
    let r := extended b (a % b)
    ⟨⟨r.value.g, r.value.y, r.value.x - (↑(a / b) : ℤ) * r.value.y⟩, 1 + r.cost⟩
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem specification (a b : ℕ) :
    let r := extended a b
    r.cost = (compute a b).cost ∧ r.value.g = Nat.gcd a b ∧
    (a : ℤ) * r.value.x + (b : ℤ) * r.value.y = r.value.g := by
  by_cases h : b = 0
  · subst b
    simp [extended, Measured.pure]
  have pos := Nat.pos_of_ne_zero h
  have ⟨cost, g, eq⟩ := specification b (a % b)
  rw [extended, dite_eq_right h, step pos]
  dsimp only
  refine ⟨by rw [cost], by rw [g, Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a % b)], ?_⟩
  have div : (↑(a % b) : ℤ) + b * ↑(a / b) = a := by exact_mod_cast Nat.mod_add_div a b
  calc
    _ = (↑(a % b) + (b : ℤ) * ↑(a / b)) * (extended b (a % b)).value.y +
        ↑b * ((extended b (a % b)).value.x - ↑(a / b) * (extended b (a % b)).value.y) := by rw [div]
    _ = _ := by rw [← eq]; ring
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem budget (a b : ℕ) : (extended a b).cost ≤ 2 * Nat.log 2 b + 1 :=
  (specification a b).1.trans_le (compute_spec a b).1

/-- Solve a x + b y = c, including the zero equation. -/
def solve (a b : ℕ) (c : ℤ) : Measured Division (Option (ℤ × ℤ)) :=
  (extended a b).map fun r =>
    if (r.g : ℤ) ∣ c then some (r.x * (c / r.g), r.y * (c / r.g)) else none

theorem solve_cost (a b : ℕ) (c : ℤ) : (solve a b c).cost = (compute a b).cost :=
  (specification a b).1

theorem solve_spec (a b : ℕ) (c : ℤ) :
    match (solve a b c).value with
    | some (x,y) => (a : ℤ) * x + b * y = c
    | none => ∀ x y : ℤ, (a : ℤ) * x + b * y ≠ c := by
  have ⟨_,g,eq⟩ := specification a b
  simp only [solve, Measured.map]
  by_cases h : ((extended a b).value.g : ℤ) ∣ c
  · rw [ite_eq_left h]
    dsimp only
    rw [← mul_assoc, ← mul_assoc, ← add_mul, eq, Int.mul_ediv_cancel' h]
  · rw [ite_eq_right h]
    intro x y he
    apply h
    rw [g, ← he]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left a b))
      (Int.dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right a b))

/-- Return a representative x for a x ≡ c (mod m). -/
def congruence (a m : ℕ) (c : ℤ) : Measured Division (Option ℤ) :=
  (solve a m c).map (Option.map fun xy => xy.1 % m)

theorem congruence_cost (a m : ℕ) (c : ℤ) : (congruence a m c).cost = (compute a m).cost :=
  solve_cost a m c

theorem congruence_spec (a m : ℕ) (c : ℤ) :
    match (congruence a m c).value with
    | some x => ((a : ℤ) * x) % m = c % m
    | none => ∀ x : ℤ, ((a : ℤ) * x) % m ≠ c % m := by
  have hs := solve_spec a m c
  simp only [congruence, Measured.map]
  cases e : (solve a m c).value with
  | none =>
    rw [e] at hs
    intro x h
    apply hs x (c / m - (↑a * x) / m)
    rw [mul_sub]
    have := Int.emod_add_mul_ediv (↑a * x) m
    have := Int.emod_add_mul_ediv c m
    omega
  | some xy =>
    obtain ⟨x,y⟩ := xy
    rw [e] at hs
    change ↑a * x + ↑m * y = c at hs
    change ((a : ℤ) * (x % m)) % m = c % m
    rw [← hs, Int.add_mul_emod_self_left, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

def inverse (a m : ℕ) : Measured Division (Option ℤ) := congruence a m 1

theorem inverse_spec (a m : ℕ) :
    match (inverse a m).value with
    | some x => ((a : ℤ) * x) % m = 1 % (m : ℤ)
    | none => ∀ x : ℤ, ((a : ℤ) * x) % m ≠ 1 % (m : ℤ) :=
  congruence_spec a m 1

theorem inverse_cost (a m : ℕ) : (inverse a m).cost = (compute a m).cost :=
  congruence_cost a m 1

/-- Merge residues without assuming coprimality. No normalization is needed
for finding one witness, so the same operation also handles modulus zero. -/
def merge (a b : ℕ) (r s : ℤ) : Measured Division (Option ℤ) :=
  (solve a b (s - r)).map (Option.map fun xy => r + a * xy.1)

theorem merge_cost (a b : ℕ) (r s : ℤ) : (merge a b r s).cost = (compute a b).cost :=
  solve_cost a b (s - r)

theorem merge_spec (a b : ℕ) (r s : ℤ) :
    match (merge a b r s).value with
    | some z => z % a = r % a ∧ z % b = s % b
    | none => ¬ ∃ z : ℤ, z % a = r % a ∧ z % b = s % b := by
  have hs := solve_spec a b (s - r)
  simp only [merge, Measured.map]
  cases e : (solve a b (s - r)).value with
  | some xy =>
    obtain ⟨x,y⟩ := xy
    rw [e] at hs
    change ↑a * x + ↑b * y = s - r at hs
    change (r + ↑a * x) % a = r % a ∧ (r + ↑a * x) % b = s % b
    refine ⟨Int.add_mul_emod_self_left .., ?_⟩
    rw [show r + ↑a * x = s + ↑b * (-y) by rw [mul_neg]; omega, Int.add_mul_emod_self_left]
  | none =>
    rw [e] at hs
    rintro ⟨z, ha, hb⟩
    apply hs (z / a - r / a) (s / b - z / b)
    rw [mul_sub, mul_sub]
    have := Int.emod_add_mul_ediv z a
    have := Int.emod_add_mul_ediv z b
    have := Int.emod_add_mul_ediv r a
    have := Int.emod_add_mul_ediv s b
    omega

theorem class_iff (a b : ℕ) (x y : ℤ) :
    x % (a.lcm b) = y % (a.lcm b) ↔ (x % a = y % a ∧ x % b = y % b) := by
  simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,Int.natCast_dvd]
  exact ⟨fun d => ⟨(Nat.dvd_lcm_left _ _).trans d,(Nat.dvd_lcm_right _ _).trans d⟩,
    fun h => Nat.lcm_dvd h.1 h.2⟩

/-- Normalize a merge using a supplied common period. Separating the period
lets repeated instances reuse the same lcm without charging another gcd. -/
def canonical (a b period : ℕ) (r s : ℤ) :=
  (merge a b r s).map (Option.map fun x : ℤ => x % (period : ℤ))

theorem canonical_spec (a b : ℕ) (r s : ℤ) :
    match (canonical a b (a.lcm b) r s).value with
    | some z =>
      (0 < a.lcm b → 0 ≤ z ∧ z < (a.lcm b : ℤ)) ∧
      ∀ x : ℤ, x % a = r % a ∧ x % b = s % b ↔ x % (a.lcm b) = z
    | none => ¬ ∃ x : ℤ, x % a = r % a ∧ x % b = s % b := by
  have e := merge_spec a b r s
  simp only [canonical,Measured.map]
  cases h : (merge a b r s).value with
  | none => rw [h] at e; exact e
  | some y =>
    rw [h] at e
    change y % a = r % a ∧ y % b = s % b at e
    refine ⟨fun pos => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩,?_⟩
    intro x
    rw [class_iff,e.1,e.2]

theorem canonical_cost (a b p : ℕ) (r s : ℤ) :
    (canonical a b p r s).cost = (compute a b).cost := merge_cost a b r s

end AlgorithmAnalysis.Bezout
