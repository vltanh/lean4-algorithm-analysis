module
public meta import Lean
import all GraphRAM
import all GraphRAM.Analysis
import all GraphRAM.Analysis.Cost
import all GraphRAM.Analysis.Expansion
import all GraphRAM.Analysis.Heap
import all GraphRAM.Analysis.Reachability
import all GraphRAM.Analysis.Relaxation
import all GraphRAM.Analysis.Traversal
import all GraphRAM.Applications.Applications
import all GraphRAM.Applications.Clauses
import all GraphRAM.Applications.Coloring
import all GraphRAM.Applications.Total
import all GraphRAM.Engine.Contract
import all GraphRAM.Engine.Dijkstra
import all GraphRAM.Engine.Distances
import all GraphRAM.Engine.Dual
import all GraphRAM.Engine.Extensions
import all GraphRAM.Engine.Flow
import all GraphRAM.Engine.Load
import all GraphRAM.Engine.Model
import all GraphRAM.Engine.Phase
import all GraphRAM.Engine.Program
import all GraphRAM.Engine.Propagation
import all GraphRAM.Engine.Relax
import all GraphRAM.Engine.Scan
import all GraphRAM.Engine.Sources
import all GraphRAM.Engine.StoerWagner
import all GraphRAM.Engine.Update
import all GraphRAM.Flow.CutTree
import all GraphRAM.Flow.EdmondsKarp
import all GraphRAM.Flow.Flow
import all GraphRAM.Flow.Levels
import all GraphRAM.Flow.Route
import all GraphRAM.Forests.Boruvka
import all GraphRAM.Forests.Forest
import all GraphRAM.Matching.Assignment
import all GraphRAM.Matching.Augment
import all GraphRAM.Matching.Greedy
import all GraphRAM.Matching.Matching
import all GraphRAM.Nagamochi1992.Defs
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.DeleteMax
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Heap
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Rank
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Slots
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Trees
import all GraphRAM.Nagamochi1992.External.FredmanTarjan1984.PriorityQueue
import all GraphRAM.Nagamochi1992.Machine.Basic
import all GraphRAM.Nagamochi1992.Machine.Loops
import all GraphRAM.Nagamochi1992.Machine.Notation
import all GraphRAM.Nagamochi1992.Programs.Chain
import all GraphRAM.Nagamochi1992.Programs.Code
import all GraphRAM.Nagamochi1992.Programs.Representation
import all GraphRAM.Paths.BellmanFord
import all GraphRAM.Paths.Bottleneck
import all GraphRAM.Paths.Closure
import all GraphRAM.Paths.DAG
import all GraphRAM.Paths.Johnson
import all GraphRAM.Paths.MatrixRAM
import all GraphRAM.Paths.Paths
import all GraphRAM.Prim.Certificate
import all GraphRAM.Prim.Charges
import all GraphRAM.Prim.Multi
import all GraphRAM.Prim.Optimal
import all GraphRAM.Prim.Program
import all GraphRAM.Prim.Repair
import all GraphRAM.Prim.Scan
import all GraphRAM.Traversal.Accounting
import all GraphRAM.Traversal.Bucket
import all GraphRAM.Traversal.Connectivity
import all GraphRAM.Traversal.Core
import all GraphRAM.Traversal.Coverage
import all GraphRAM.Traversal.Kahn
import all GraphRAM.Traversal.Lowlink
import all GraphRAM.Traversal.Metrics
import all GraphRAM.Traversal.Rank
import all GraphRAM.Traversal.Reduction
import all Palomar.Solution

/-! Public theorems with source locations, grouped by their defining module. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`GraphRAM).isPrefixOf name || name == `Palomar.Solution then
      for c in data.constNames do
        if c.isInternal || isPrivateName c then continue
        let some (.thmInfo _) := env.find? c | continue
        let some ranges ← findDeclarationRanges? c | continue
        IO.println s!"{name}\t{ranges.selectionRange.pos.line}\t{c}"
