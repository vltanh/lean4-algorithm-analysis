module
public import AlgorithmAnalysis.Graphs.PriorityScan.Program
public import AlgorithmAnalysis.RAM.Dual

/-! The compiler accepts the shortest path priority update. -/

@[expose] public section

namespace AlgorithmAnalysis.Dual
open Engine
def dijkstra := compile (greedy Engine.path)
theorem checked : validP (greedy Engine.path) = true := by decide
end AlgorithmAnalysis.Dual
