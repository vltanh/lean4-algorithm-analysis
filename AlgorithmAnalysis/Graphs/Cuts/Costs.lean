module
public import AlgorithmAnalysis.Graphs.Cuts.NagamochiIbaraki
public import AlgorithmAnalysis.RAM.Charges

/-! Maximum charges for individual instructions in the cut programs. -/

@[expose] public section

namespace AlgorithmAnalysis.Charges
open AlgorithmAnalysis.NagamochiIbaraki

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem cut_peaks : peak fee computeMinCut = 9 ∧
    peak fee computeConnectivityFast = 9 ∧ peak fee checkConnectivity = 7 := by decide

end AlgorithmAnalysis.Charges
