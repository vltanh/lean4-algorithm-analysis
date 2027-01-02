module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Basic

/-!
# Comparing binary words

A differing bit decides a comparison when all higher bits agree. An
arbitrary query word can have higher bits than either stored operand.
-/

@[expose] public section
namespace AlgorithmAnalysis.XorWords
variable {w x y z : ℕ}

theorem up (w : ℕ) : 2^w < 2^(w+1) :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem below (hx : x < 2^(w+1)) (lo : x.testBit w = false) : x < 2^w := by
  apply Nat.lt_of_not_ge
  intro ge
  have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hx
  simp [lo] at this

theorem cancel (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem reverse (x y : ℕ) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem swap (x y z : ℕ) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

theorem dominates (hy : y < 2^(w+1)) (hz : z < 2^(w+1))
    (hi : (x ^^^ y).testBit w = true) (lo : (x ^^^ z).testBit w = false) :
    x ^^^ z < x ^^^ y := by
  have large : 2^w ≤ (x ^^^ y) % 2^(w+1) :=
    Nat.ge_two_pow_of_testBit (by simp [hi])
  have small : (x ^^^ z) % 2^(w+1) < 2^w :=
    below (Nat.mod_lt _ (Nat.two_pow_pos _)) (by simp [lo])
  have a := Nat.mod_add_div (x ^^^ y) (2^(w+1))
  have b := Nat.mod_add_div (x ^^^ z) (2^(w+1))
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hy, Nat.xor_zero] at a
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hz, Nat.xor_zero] at b
  omega

/-- A pivot at position `w` toggles that bit and preserves the higher bits. -/
abbrev Pivot (w p : ℕ) := 2^w ≤ p ∧ p < 2^(w+1)

theorem Pivot.bit (h : Pivot w x) : x.testBit w = true :=
  Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h.1 h.2

theorem clear (hx : Pivot w x) (hy : Pivot w y) : x ^^^ y < 2^w :=
  below (Nat.xor_lt_two_pow hx.2 hy.2) (by simp [Nat.testBit_xor, hx.bit, hy.bit])

def mask (w : ℕ) (b : Bool) := if b then 2^w else 0

theorem mask_bound (w : ℕ) (b : Bool) : mask w b < 2^(w+1) := by
  cases b
  · exact Nat.two_pow_pos _
  · exact up _

theorem mask_bit (w : ℕ) (b : Bool) : (mask w b).testBit w = b := by
  cases b <;> simp [mask]

def join (w : ℕ) (b : Bool) (x : ℕ) := mask w b ^^^ x

theorem join_bound (b : Bool) (hx : x < 2^w) : join w b x < 2^(w+1) :=
  Nat.xor_lt_two_pow (mask_bound w b) (Nat.lt_trans hx (up _))

theorem join_bit (b : Bool) (hx : x < 2^w) : (join w b x).testBit w = b := by
  rw [join, Nat.testBit_xor, mask_bit, Nat.testBit_lt_two_pow hx]
  simp

theorem peel (hx : x < 2^(w+1)) : join w (x.testBit w) x < 2^w := by
  apply below (Nat.xor_lt_two_pow (mask_bound w _) hx)
  simp [Nat.testBit_xor, mask_bit]

@[simp] theorem join_twice (w : ℕ) (b : Bool) (x : ℕ) : join w b (join w b x) = x :=
  cancel _ _

end AlgorithmAnalysis.XorWords
