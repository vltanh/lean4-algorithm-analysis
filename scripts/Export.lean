module
public import AlgorithmAnalysis
public meta import AlgorithmAnalysis
public import Lean.Data.Json

@[expose] public section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open AlgorithmAnalysis AlgorithmAnalysis.RAM AlgorithmAnalysis.NagamochiIbaraki Lean
deriving instance ToJson for NatExpr, RealExpr, Test, Program
#eval IO.println (toJson [Prim.prim, computeMinCut, computeConnectivityFast, checkConnectivity,
  Engine.greedy .weight, Dual.dijkstra, Dijkstra.dijkstra, SW.stoerWagner, Engine.greedy .src]).compress
