module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Difference-form Karatsuba. Count leaf products and half-widths
of internal nodes. The latter prices linear-time split/recombination. -/

@[expose] public section
namespace AlgorithmAnalysis.Karatsuba

structure Result where
  value : ℤ
  products : ℕ
  widths : ℕ

def restore (a : ℤ) (z : ℤ) := if a < 0 then -z else z

theorem signed (a b : ℤ) : restore a ((a.natAbs : ℤ) * b) = a*b := by
  unfold restore
  split
  · have h : (a.natAbs : ℤ) = -a := by omega
    rw [h,neg_mul,neg_neg]
  · rw [Int.natAbs_of_nonneg (by omega)]

def mul : ℕ → ℕ → ℕ → Result
  | 0,x,y => ⟨(x : ℤ)*y,1,0⟩
  | k+1,x,y =>
    let b := 2^(2^k : ℕ)
    let u := (↑(x/b) : ℤ) - ↑(x%b)
    let v := (↑(y/b) : ℤ) - ↑(y%b)
    let hi := mul k (x/b) (y/b)
    let lo := mul k (x%b) (y%b)
    let dif := mul k u.natAbs v.natAbs
    let mid := hi.value + lo.value - restore u (restore v dif.value)
    ⟨hi.value * b * b + mid * b + lo.value,
     hi.products + lo.products + dif.products,
     hi.widths + lo.widths + dif.widths + 2^k⟩

theorem halves (k x : ℕ) (h : x < 2^(2^(k+1) : ℕ)) :
    let b := 2^(2^k : ℕ)
    x/b < b ∧ x%b < b ∧ ((↑(x/b) : ℤ) - ↑(x%b)).natAbs < b := by
  let b : ℕ := 2^(2^k : ℕ)
  have p : 0 < b := Nat.two_pow_pos _
  have a : x/b < b := by
    rw [Nat.div_lt_iff_lt_mul p]
    rw [pow_succ, mul_two, pow_add] at h
    exact h
  have c := Nat.mod_lt x p
  have diff (m u v : ℕ) (hu : u < m) (hv : v < m) : ((u : ℤ)-v).natAbs < m := by
    by_cases z : 0 ≤ (u : ℤ)-v
    · have := Int.natAbs_of_nonneg z; omega
    · have hz := Int.natAbs_of_nonneg (show 0 ≤ -((u : ℤ)-v) by omega)
      rw [Int.natAbs_neg] at hz
      omega
  exact ⟨a,c,diff b _ _ a c⟩

theorem correct (k x y : ℕ) (hx : x < 2^(2^k : ℕ)) (hy : y < 2^(2^k : ℕ)) :
    (mul k x y).value = (x : ℤ)*y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b,c⟩ := halves k x hx
    obtain ⟨d,e,f⟩ := halves k y hy
    rw [mul]
    simp only [ih _ _ a d, ih _ _ b e, ih _ _ c f]
    let m : ℕ := 2^(2^k : ℕ)
    have r (u v : ℤ) : restore u (restore v ((u.natAbs : ℤ)*v.natAbs)) = u*v := by
      rw [mul_comm, signed, mul_comm, signed]
    rw [r]
    have eq (z : ℕ) : (↑(z%m) : ℤ) + m * ↑(z/m) = z := by
      exact_mod_cast Nat.mod_add_div z m
    conv => rhs; rw [← eq x, ← eq y]
    unfold m
    ring

theorem count (k x y : ℕ) :
    (mul k x y).products = 3^k ∧ (mul k x y).widths + 2^k = 3^k := by
  induction k generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let m : ℕ := 2^(2^k : ℕ)
    have h := ih (x/m) (y/m)
    have l := ih (x%m) (y%m)
    have z := ih ((↑(x/m) : ℤ) - ↑(x%m)).natAbs ((↑(y/m) : ℤ) - ↑(y%m)).natAbs
    unfold m at *
    simp only [mul, pow_succ 3 k,pow_succ 2 k]
    omega

end AlgorithmAnalysis.Karatsuba
