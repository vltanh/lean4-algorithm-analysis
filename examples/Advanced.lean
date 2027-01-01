import AlgorithmAnalysis.Advanced

open AlgorithmAnalysis

-- The last append copies eight of the fifteen old elements copied so far.
example : (Doubling.run 8).cost = 7 ∧ (Doubling.run 9).cost = 15 := by decide

example : (RankCarry.build 16).cost = 15 := by decide

example : (FibTable.naive 10).cost = 177 ∧ (FibTable.tabulate 10).cost = 9 := by decide

example : (InversionCount.count [5,2,2,1]).value.2 = 5 := by
  rw [(InversionCount.correct _).2.2]
  simp [Ordering.inversions]

example (n : ℕ) (h : 0 < n) : (Doubling.run n).cost < 2*n :=
  Doubling.strict n h

example (w p : ℕ → ℕ) (xs : List ℕ) (c : ℕ) (fits : ∀ x ∈ xs, w x ≤ c) :
    let z := ProfitScaling.solve w p xs c 10
    9 * (Packing.pack w p c xs).value.gain ≤ 10 * Packing.total p z.value :=
  (ProfitScaling.approximation w p xs c 10 fits _ (Packing.pack_spec w p c xs).2).2.2.2
