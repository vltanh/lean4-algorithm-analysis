module
public import AlgorithmAnalysis.Graphs.Forests.Prim.Program
public import AlgorithmAnalysis.RAM.Charges

/-! Expression costs for the maximum spanning forest program. -/

@[expose] public section

namespace AlgorithmAnalysis.Charges
open AlgorithmAnalysis.RAM

theorem prim_peak : peak fee Prim.prim = 6 := by decide

theorem prim_fine {G : Prim.Network} {s : Memory} (inp : Prim.Input G s) :
    ∃ u t, Bill fee Prim.prim s u t ∧ u ≤ 6 * Prim.time G.n G.m ∧
    Prim.Certificate G (t.realArray "r") (t.natArray "par") :=
  within (Prim.prim_spec inp) prim_peak.le

end AlgorithmAnalysis.Charges
