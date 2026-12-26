module
public import AlgorithmAnalysis.Graphs.PriorityScan.Program
public import AlgorithmAnalysis.RAM.Charges

/-! Expression charges for the generic priority scan. -/

@[expose] public section

namespace AlgorithmAnalysis.Charges
open Engine AlgorithmAnalysis.RAM
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem rule_peaks : peak fee (greedy .weight) = 6 ∧ peak fee (greedy Engine.path) = 9 ∧
    peak fee (greedy Engine.attach) = 9 := by decide

theorem generic_fine {G : Network} {s : Memory} (d : Rule) (inp : Input G s) :
    ∃ u t, Bill fee (greedy d) s u t ∧ u ≤ peak fee (greedy d) * time G.n G.m ∧
      Trace d G ∅ (t.realArray "r") (t.natArray "par") (t.nat "x") (t.nat "pen") :=
  within (greedy_spec d inp) le_rfl

end AlgorithmAnalysis.Charges
