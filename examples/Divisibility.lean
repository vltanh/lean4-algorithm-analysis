module
public import AlgorithmAnalysis.Arithmetic.CoprimePairs
public import AlgorithmAnalysis.Arithmetic.Multiples
public import AlgorithmAnalysis.Arithmetic.Orbits
public import AlgorithmAnalysis.Arithmetic.SieveBounds
public meta import AlgorithmAnalysis.Arithmetic.CoprimePairs
public meta import AlgorithmAnalysis.Arithmetic.Multiples
public meta import AlgorithmAnalysis.Arithmetic.Orbits
public meta import AlgorithmAnalysis.Arithmetic.SieveBounds

/-! # Counting with divisors -/
@[expose] public section
namespace Divisibility
open AlgorithmAnalysis

/- The least factor of 30 is 2. Eratosthenes marks it for 2, 3 and 5.
Euler's sieve visits it only from its parent 15. -/
def labels := (LinearSieve.build 30).value
#guard labels.primes == #[2,3,5,7,11,13,17,19,23,29]
#guard Sieve.read labels.factors 0 30 == 2
#guard LinearSieve.parent 30 == 15
#guard (LinearSieve.build 30).cost == 2*29+19
#guard (Sieve.full 30).cost == 31+4+14+8+2
#guard Sieve.read (Sieve.block 27 30 4 (fun p => decide p.Prime)).value 27 30 == 2

theorem same_factor {i n : ℕ} (lo : 2 ≤ i) (hi : i ≤ n) :
    Sieve.read (Sieve.full n).value 0 i =
    Sieve.read (LinearSieve.build n).value.factors 0 i :=
  ((Sieve.full_spec n).1 i lo hi).trans ((LinearSieve.build_spec n).1 i lo hi).symm

/- A repeated prime factor makes μ vanish. The row stores φ, μ and
the number of positive divisors. -/
def table := (DivisorTables.build 30).value
#guard DivisorTables.entry table 12 == ⟨4,0,6⟩
#guard DivisorTables.entry table 30 == ⟨8,-1,8⟩

/- Each 2 forms a pair with 3. The 1 forms a pair with every later entry. -/
#guard (CoprimePairs.count 6 [1,2,2,3,6]).value == 6
#guard (CoprimePairs.count 6 [1,2,2,3,6]).cost == 37

/- Including 4 or 0 in the list leaves the set of multiples unchanged. -/
#guard (Multiples.count 20 [2,5]).value == 12
#guard (Multiples.count 20 [2,4,5,0]).value == 12
#guard (Multiples.count 20 [2,4,5,0]).cost == 15

/- For binary necklaces of length four the shifts fix 16, 2, 4 and 2
colorings. Average these values over the rotations. -/
#guard (Orbits.sumRotations 4 2 4).value == 24
#guard (Orbits.necklaces 4 2).value == 6
#guard (Orbits.necklaces 6 3).value == 130

example (G X : Type) [Group G] [MulAction G X] [Fintype G] [Fintype X] [DecidableEq X] :
    (Orbits.enumerate G X).value = Nat.card (MulAction.orbitRel.Quotient G X) :=
  (Orbits.enumerate_spec G X).1

end Divisibility
