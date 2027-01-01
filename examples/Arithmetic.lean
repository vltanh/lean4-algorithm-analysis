module
public import AlgorithmAnalysis.Arithmetic
public import AlgorithmAnalysis.Advanced.Tables
public meta import AlgorithmAnalysis.Arithmetic
public meta import AlgorithmAnalysis.Advanced.Tables

/-! # Integer algorithms and their units -/
@[expose] public section
namespace ArithmeticExamples
open AlgorithmAnalysis

#eval Power.linear (2 : ℕ) 15
#eval Power.binary (2 : ℕ) 15
#eval Power.binary (2 : ℕ) 16
#guard (Power.linear (2 : ℕ) 15).cost == 14
#guard (Power.binary (2 : ℕ) 15).cost == 6
#guard (Power.binary (2 : ℕ) 16).cost == 4

/-- Raising a value to a power of two uses only squarings. -/
theorem squarings {M : Type} [Monoid M] (x : M) (k : ℕ) :
    (Power.binary x (2^k)).cost = k :=
  (Power.binary_spec _ _).2.trans (Power.single_bit k)

#eval FibTable.naive 10
#eval FibTable.tabulate 10
#eval Fibonacci.fast 10
#guard (FibTable.naive 10).cost == 177
#guard (FibTable.tabulate 10).cost == 9
#guard (Fibonacci.fast 10).cost == 9

/-- The iterative and doubling algorithms count different operations. -/
theorem agree (n : ℕ) :
    (Fibonacci.fast n).value = (FibTable.tabulate n).value :=
  (Fibonacci.fast_spec n).1.trans (FibTable.tabulate_exact n).1.symm

#eval Euclid.compute 89 55
#guard (Euclid.compute 89 55).cost == 9
#guard (Euclid.compute 89 55).value == 1

/-- No second input smaller than 55 can force that many divisions. -/
theorem smaller (a b : ℕ) (h : b < 55) : (Euclid.compute a b).cost < 9 := by
  by_contra! many
  have fib := (Euclid.worst_case 8 b).mp ⟨a, b, le_rfl, many⟩
  rw [show Nat.fib (8+2) = 55 by decide] at fib
  omega

end ArithmeticExamples
