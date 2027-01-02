module
public import AlgorithmAnalysis.Advanced.Tables
public import AlgorithmAnalysis.Arithmetic
public meta import AlgorithmAnalysis.Advanced.Tables
public meta import AlgorithmAnalysis.Arithmetic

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

/- The boundary test raises the candidate to the given power. -/
#guard (Roots.root 1000 3).value == 10
#guard (Roots.root 999 3).value == 9

/- A modular inverse may fail. Two consistent residues have a
canonical answer modulo the least common multiple. -/
#guard (Bezout.inverse 7 23).value == some 10
#guard (Bezout.inverse 6 9).value == none
#guard (Bezout.solve 0 0 0).value == some (0,0)
#guard (Bezout.congruence 4 10 3).value == none
#guard (Bezout.merge 6 10 3 4).value == none
#guard (Bezout.merge 6 10 3 7).value.any (fun z => z % 6 == 3 && z % 10 == 7)

#guard (Bezout.canonical 6 10 30 3 7).value == some 27
#guard (Bezout.canonical 0 10 0 (-3) 7).value == some (-3)

/- A block must include marks from primes below its first position. -/
#guard Sieve.read (Sieve.build 169).value 0 169 == 13
#guard Sieve.read (Sieve.build 100).value 0 97 == 97
#guard Sieve.read (Sieve.segment 45 52 6 (fun p => decide p.Prime)).value 45 49 == 7

/- Floor division rounds toward negative infinity. A long interval
forces the full Euclidean trace for every intercept. -/
#guard (FloorSum.compute 10 7 3 4).value == 21
#guard (FloorSum.compute 10 7 (-3) (-4)).value == -29
#guard (FloorSum.interval (-3) 5 7 (-4) (-2)).value == -8
#guard (FloorSum.interval 5 (-3) 7 4 2).value == 0
#guard (FloorSum.compute 13 13 8 (-5)).cost == 6
#guard (FloorSum.compute 13 13 8 1000).cost == 6
#guard (FloorSum.compute 1 13 8 0).cost == 1

/- The final gcd-sized block of residues is [8,12). With slope 8
modulo 12, each extra position accounts for four more intercepts. -/
#guard (List.range 5).map (fun n => (FloorSum.longest n 12 8).card) == [0,4,8,12,12]
#guard (FloorSum.longest 1 8 5) == {7}
#guard (FloorSum.longest 2 8 5) == {2,7}

example (b : ℤ) : (FloorSum.compute 3 12 8 b).cost = FloorSum.limit 12 8 :=
  (FloorSum.every_iff 3 (by decide) (by decide)).mpr (by decide) b

theorem same_rounds (n m : ℕ) (a b c : ℤ) (hm : 0 < m) (hn : m ≤ n) :
    (FloorSum.compute n m a b).cost = (FloorSum.compute n m a c).cost :=
  ((FloorSum.sharp m a b hm).2.1 n hn).trans ((FloorSum.sharp m a c hm).2.1 n hn).symm

end ArithmeticExamples
