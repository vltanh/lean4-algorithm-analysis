module
public meta import Lean
import all AlgorithmAnalysis
import all AlgorithmAnalysis.Core
import all AlgorithmAnalysis.Core.Assign
import all AlgorithmAnalysis.Core.Choice
import all AlgorithmAnalysis.Core.Complexity
import all AlgorithmAnalysis.Core.Constraints
import all AlgorithmAnalysis.Core.Cost
import all AlgorithmAnalysis.Core.Divide
import all AlgorithmAnalysis.Core.History
import all AlgorithmAnalysis.Core.Joint
import all AlgorithmAnalysis.Core.Ledger
import all AlgorithmAnalysis.Core.Minimize
import all AlgorithmAnalysis.Core.Parametric
import all AlgorithmAnalysis.Core.Permute
import all AlgorithmAnalysis.Core.Tabulate
import all AlgorithmAnalysis.Core.Threshold
import all AlgorithmAnalysis.Dynamic
import all AlgorithmAnalysis.Dynamic.Cutting
import all AlgorithmAnalysis.Dynamic.Grid
import all AlgorithmAnalysis.Dynamic.MatrixChain
import all AlgorithmAnalysis.Dynamic.Packing
import all AlgorithmAnalysis.Dynamic.Pascal
import all AlgorithmAnalysis.Dynamic.Scheduling
import all AlgorithmAnalysis.Graphs
import all AlgorithmAnalysis.Graphs.Applications.Applications
import all AlgorithmAnalysis.Graphs.Applications.Clauses
import all AlgorithmAnalysis.Graphs.Applications.Coloring
import all AlgorithmAnalysis.Graphs.Applications.Constraints
import all AlgorithmAnalysis.Graphs.Applications.Hamilton
import all AlgorithmAnalysis.Graphs.Applications.Implications
import all AlgorithmAnalysis.Graphs.Applications.Total
import all AlgorithmAnalysis.Graphs.Applications.Tours
import all AlgorithmAnalysis.Graphs.Engine.Contract
import all AlgorithmAnalysis.Graphs.Engine.Dijkstra
import all AlgorithmAnalysis.Graphs.Engine.Distances
import all AlgorithmAnalysis.Graphs.Engine.Dual
import all AlgorithmAnalysis.Graphs.Engine.Extensions
import all AlgorithmAnalysis.Graphs.Engine.Flow
import all AlgorithmAnalysis.Graphs.Engine.Load
import all AlgorithmAnalysis.Graphs.Engine.Model
import all AlgorithmAnalysis.Graphs.Engine.Phase
import all AlgorithmAnalysis.Graphs.Engine.Program
import all AlgorithmAnalysis.Graphs.Engine.Propagation
import all AlgorithmAnalysis.Graphs.Engine.Relax
import all AlgorithmAnalysis.Graphs.Engine.Scan
import all AlgorithmAnalysis.Graphs.Engine.Sources
import all AlgorithmAnalysis.Graphs.Engine.StoerWagner
import all AlgorithmAnalysis.Graphs.Engine.Update
import all AlgorithmAnalysis.Graphs.Flow.CutTree
import all AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
import all AlgorithmAnalysis.Graphs.Flow.Flow
import all AlgorithmAnalysis.Graphs.Flow.Levels
import all AlgorithmAnalysis.Graphs.Flow.Route
import all AlgorithmAnalysis.Graphs.Forests.Boruvka
import all AlgorithmAnalysis.Graphs.Forests.Disjoint
import all AlgorithmAnalysis.Graphs.Forests.Forest
import all AlgorithmAnalysis.Graphs.Forests.SortedForest
import all AlgorithmAnalysis.Graphs.Matching.Assignment
import all AlgorithmAnalysis.Graphs.Matching.Augment
import all AlgorithmAnalysis.Graphs.Matching.Bipartite
import all AlgorithmAnalysis.Graphs.Matching.Greedy
import all AlgorithmAnalysis.Graphs.Matching.Matching
import all AlgorithmAnalysis.Graphs.Paths.AllPairs
import all AlgorithmAnalysis.Graphs.Paths.BellmanFord
import all AlgorithmAnalysis.Graphs.Paths.Bottleneck
import all AlgorithmAnalysis.Graphs.Paths.Closure
import all AlgorithmAnalysis.Graphs.Paths.DAG
import all AlgorithmAnalysis.Graphs.Paths.Heuristic
import all AlgorithmAnalysis.Graphs.Paths.Johnson
import all AlgorithmAnalysis.Graphs.Paths.MatrixRAM
import all AlgorithmAnalysis.Graphs.Paths.Paths
import all AlgorithmAnalysis.Graphs.Prim.Certificate
import all AlgorithmAnalysis.Graphs.Prim.Charges
import all AlgorithmAnalysis.Graphs.Prim.Multi
import all AlgorithmAnalysis.Graphs.Prim.Optimal
import all AlgorithmAnalysis.Graphs.Prim.Program
import all AlgorithmAnalysis.Graphs.Prim.Repair
import all AlgorithmAnalysis.Graphs.Prim.Scan
import all AlgorithmAnalysis.Graphs.Prim.Ties
import all AlgorithmAnalysis.Graphs.Rules
import all AlgorithmAnalysis.Graphs.Rules.EdgeList
import all AlgorithmAnalysis.Graphs.Rules.Expansion
import all AlgorithmAnalysis.Graphs.Rules.Heap
import all AlgorithmAnalysis.Graphs.Rules.Reachability
import all AlgorithmAnalysis.Graphs.Rules.Relaxation
import all AlgorithmAnalysis.Graphs.Rules.Setting
import all AlgorithmAnalysis.Graphs.Rules.Traversal
import all AlgorithmAnalysis.Graphs.Traversal.Accounting
import all AlgorithmAnalysis.Graphs.Traversal.Bucket
import all AlgorithmAnalysis.Graphs.Traversal.Connectivity
import all AlgorithmAnalysis.Graphs.Traversal.Core
import all AlgorithmAnalysis.Graphs.Traversal.Coverage
import all AlgorithmAnalysis.Graphs.Traversal.Cycle
import all AlgorithmAnalysis.Graphs.Traversal.Kahn
import all AlgorithmAnalysis.Graphs.Traversal.Lifting
import all AlgorithmAnalysis.Graphs.Traversal.Lowlink
import all AlgorithmAnalysis.Graphs.Traversal.Metrics
import all AlgorithmAnalysis.Graphs.Traversal.Postorder
import all AlgorithmAnalysis.Graphs.Traversal.Rank
import all AlgorithmAnalysis.Graphs.Traversal.Reduction
import all AlgorithmAnalysis.Graphs.Traversal.Routes
import all AlgorithmAnalysis.Nagamochi1992.Defs
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.DeleteMax
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Heap
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Rank
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Slots
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.HollowHeap.Trees
import all AlgorithmAnalysis.Nagamochi1992.External.FredmanTarjan1984.PriorityQueue
import all AlgorithmAnalysis.Nagamochi1992.Machine.Basic
import all AlgorithmAnalysis.Nagamochi1992.Machine.Loops
import all AlgorithmAnalysis.Nagamochi1992.Machine.Notation
import all AlgorithmAnalysis.Nagamochi1992.Programs.Chain
import all AlgorithmAnalysis.Nagamochi1992.Programs.Code
import all AlgorithmAnalysis.Nagamochi1992.Programs.Representation
import all AlgorithmAnalysis.Profile
import all AlgorithmAnalysis.Profile.Basic
import all AlgorithmAnalysis.Profile.Blocks
import all AlgorithmAnalysis.Profile.Box
import all AlgorithmAnalysis.Profile.Capacity
import all AlgorithmAnalysis.Profile.Certificates
import all AlgorithmAnalysis.Profile.Chains
import all AlgorithmAnalysis.Profile.Compile
import all AlgorithmAnalysis.Profile.Digits
import all AlgorithmAnalysis.Profile.Iteration
import all AlgorithmAnalysis.Profile.LinearPrices
import all AlgorithmAnalysis.Profile.Local
import all AlgorithmAnalysis.Profile.Minimum
import all AlgorithmAnalysis.Profile.Optimize
import all AlgorithmAnalysis.Profile.Outcomes
import all AlgorithmAnalysis.Profile.Partition
import all AlgorithmAnalysis.Profile.Positional
import all AlgorithmAnalysis.Profile.Prices
import all AlgorithmAnalysis.Profile.Probes
import all AlgorithmAnalysis.Profile.Pumping
import all AlgorithmAnalysis.Profile.Queries
import all AlgorithmAnalysis.Profile.Range
import all AlgorithmAnalysis.Profile.Rigidity
import all AlgorithmAnalysis.Profile.Saturation
import all AlgorithmAnalysis.Profile.SearchBound
import all AlgorithmAnalysis.Profile.Single
import all AlgorithmAnalysis.Profile.Square
import all AlgorithmAnalysis.Profile.Tariffs
import all AlgorithmAnalysis.Sequences
import all AlgorithmAnalysis.Sequences.Boundary
import all AlgorithmAnalysis.Sequences.Frequency
import all AlgorithmAnalysis.Sequences.MaxSegment
import all AlgorithmAnalysis.Sequences.Ordering
import all AlgorithmAnalysis.Sequences.Pattern
import all AlgorithmAnalysis.Sequences.Radix
import all AlgorithmAnalysis.Sequences.Selection
import all AlgorithmAnalysis.Sequences.Subsequence
import all AlgorithmAnalysis.Structures
import all AlgorithmAnalysis.Structures.Huffman
import all AlgorithmAnalysis.Structures.Leftist
import all AlgorithmAnalysis.Structures.Queue
import all AlgorithmAnalysis.Structures.RangeIndex
import all AlgorithmAnalysis.Structures.SearchTree
import all AlgorithmAnalysis.Structures.SegmentTree
import all AlgorithmAnalysis.Structures.TwoQueue
import all Palomar.Applications.Solution
import all Palomar.Solution

/-! Source locations for theorems and algorithm definitions in the public library. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`AlgorithmAnalysis).isPrefixOf name || name == `Palomar.Solution ||
        name == `Palomar.Applications.Solution then
      for c in data.constNames do
        if c.isInternal || isPrivateName c then continue
        let some ci := env.find? c | continue
        let kind ← match ci with
          | .thmInfo _ => pure "theorem"
          | .defnInfo _ | .opaqueInfo _ => pure "definition"
          | _ => continue
        let some ranges ← findDeclarationRanges? c | continue
        IO.println s!"{name}\t{ranges.selectionRange.pos.line}\t{c}\t{kind}"
