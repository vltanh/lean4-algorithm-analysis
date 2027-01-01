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

-- Short executable instances of the same algorithms used in the bounds.
example : (HeapBuild.descending 8 8).2 = 13 := by
  rw [(HeapBuild.run 8 8 le_rfl).2.2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [HeapPaths.rise]

example : Kasai.scan List.tail [0,0,0,0,0] 0 = ([4,3,2,1,0],4) := by decide

example : FirstFit.pack 10 [2,3,4,5,6] = [[4,6],[2,3,5]] := by decide

example (s : Finset ℕ) (k : ℕ) (hk : k < s.card) :
    ∃ x c, Five.Ranked s k x ∧ c + 3 ≤ 30 * s.card := by
  obtain ⟨x,c,r⟩ := Five.terminate s k hk
  exact ⟨x,c,Five.verified r⟩

-- The same heap size permits very different costs at the next deletion.
example : Pairing.leftCount (Pairing.star 8 0) = 4 ∧
    Pairing.rightCount (Pairing.pairs (Pairing.star 8 0)) = 4 := by decide

example (k : ℕ) : Pairing.links (Pairing.star 0 k) = 0 ∧
    Pairing.links (Pairing.star k 0) = k :=
  ⟨(Pairing.deferred k).1, (Pairing.deferred k).2.1⟩
