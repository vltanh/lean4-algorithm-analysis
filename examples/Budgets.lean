module
public import AlgorithmAnalysis.Core
public meta import AlgorithmAnalysis.Core
public import AlgorithmAnalysis.Profile
public meta import AlgorithmAnalysis.Profile

@[expose] public section
/-! # Check a run against a choice of resource budgets

Counter 0 measures reads and counter 1 measures writes. A run must
fit one offered budget in every coordinate at once.
-/
open AlgorithmAnalysis.Profile
namespace Limits

def counts (reads writes : Nat) : Fin 2 → Nat := fun i => if i = 0 then reads else writes

def mixed : Finset (Fin 2 → Nat) := {counts 1 1}
def offered : Finset (Fin 2 → Nat) := {counts 2 0, counts 0 2}

#eval Blocks.test (counts 2 2) [0,1] mixed offered
#eval Blocks.test (counts 2 2) [0,1] mixed (insert (counts 1 2) offered)
#guard !Blocks.test (counts 2 2) [0,1] mixed offered
#guard Blocks.test (counts 2 2) [0,1] mixed (insert (counts 1 2) offered)

/-- Even trying every nonnegative unit price misses the failure. -/
example (read write : Nat) : read + write ≤ max (2*read) (2*write) := by omega

/-- Use the proved decision procedure to certify that neither budget suffices. -/
example : ¬ Covered mixed offered := by
  have axes : ∀ i, counts 2 2 i ≠ 0 → i ∈ ([0,1] : List (Fin 2)) := by decide
  have sub : mixed ⊆ box (counts 2 2) := by decide
  rw [← Blocks.test_spec axes mixed offered sub]
  decide

/-- A retrying operation can exit after any number of reads and one write.
State 2 can loop, but has no path to the exit at state 1. -/
def service : Network 3 (Fin 2) :=
  ⟨(· == 1), fun s => match s with
    | 0 => [(counts 1 0, 0), (counts 0 1, 1)]
    | 1 => []
    | 2 => [(counts 1 1, 2)]⟩

#eval (service.peak 0).value 0
#eval (service.peak 1).value 0
#eval (service.peak 0).value 2
#guard (service.peak 0).value 0 == .unbounded
#guard (service.peak 1).value 0 == .finite 1
#guard (service.peak 0).value 2 == .unreachable

end Limits
