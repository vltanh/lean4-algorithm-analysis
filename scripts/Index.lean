module
public meta import Lean
import all AlgorithmAnalysis
import all AlgorithmAnalysis.Core
import all AlgorithmAnalysis.Core.Assign
import all AlgorithmAnalysis.Core.Choice
import all AlgorithmAnalysis.Core.Comparison
import all AlgorithmAnalysis.Core.Complexity
import all AlgorithmAnalysis.Core.Constraints
import all AlgorithmAnalysis.Core.Cost
import all AlgorithmAnalysis.Core.Divide
import all AlgorithmAnalysis.Core.Eliminate
import all AlgorithmAnalysis.Core.Finite
import all AlgorithmAnalysis.Core.History
import all AlgorithmAnalysis.Core.Joint
import all AlgorithmAnalysis.Core.Ledger
import all AlgorithmAnalysis.Core.Minimize
import all AlgorithmAnalysis.Core.Parametric
import all AlgorithmAnalysis.Core.Permute
import all AlgorithmAnalysis.Core.Predicates
import all AlgorithmAnalysis.Core.Tabulate
import all AlgorithmAnalysis.Core.Threshold
import all AlgorithmAnalysis.DataStructures
import all AlgorithmAnalysis.DataStructures.Leftist
import all AlgorithmAnalysis.DataStructures.Queue
import all AlgorithmAnalysis.DataStructures.RangeIndex
import all AlgorithmAnalysis.DataStructures.SearchTree
import all AlgorithmAnalysis.DataStructures.SegmentTree
import all AlgorithmAnalysis.DynamicProgramming
import all AlgorithmAnalysis.DynamicProgramming.Cutting
import all AlgorithmAnalysis.DynamicProgramming.Grid
import all AlgorithmAnalysis.DynamicProgramming.MatrixChain
import all AlgorithmAnalysis.DynamicProgramming.Packing
import all AlgorithmAnalysis.DynamicProgramming.Pascal
import all AlgorithmAnalysis.DynamicProgramming.Scheduling
import all AlgorithmAnalysis.Graphs
import all AlgorithmAnalysis.Graphs.Checked
import all AlgorithmAnalysis.Graphs.Constraints
import all AlgorithmAnalysis.Graphs.Constraints.Clauses
import all AlgorithmAnalysis.Graphs.Constraints.Coloring
import all AlgorithmAnalysis.Graphs.Constraints.Exact
import all AlgorithmAnalysis.Graphs.Constraints.Implications
import all AlgorithmAnalysis.Graphs.Constraints.Models
import all AlgorithmAnalysis.Graphs.Cuts
import all AlgorithmAnalysis.Graphs.Cuts.Certificates
import all AlgorithmAnalysis.Graphs.Cuts.Certificates.Multigraph
import all AlgorithmAnalysis.Graphs.Cuts.Certificates.Repair
import all AlgorithmAnalysis.Graphs.Cuts.Certificates.Ties
import all AlgorithmAnalysis.Graphs.Cuts.Costs
import all AlgorithmAnalysis.Graphs.Cuts.NagamochiIbaraki
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Capacities
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Contract
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Phase
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Program
import all AlgorithmAnalysis.Graphs.Cuts.StoerWagner.Update
import all AlgorithmAnalysis.Graphs.EdgeArray
import all AlgorithmAnalysis.Graphs.Flow
import all AlgorithmAnalysis.Graphs.Flow.CutTree
import all AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
import all AlgorithmAnalysis.Graphs.Flow.Levels
import all AlgorithmAnalysis.Graphs.Flow.Residual
import all AlgorithmAnalysis.Graphs.Flow.Route
import all AlgorithmAnalysis.Graphs.Forests
import all AlgorithmAnalysis.Graphs.Forests.Boruvka
import all AlgorithmAnalysis.Graphs.Forests.Disjoint
import all AlgorithmAnalysis.Graphs.Forests.Kruskal
import all AlgorithmAnalysis.Graphs.Forests.Prim
import all AlgorithmAnalysis.Graphs.Forests.Prim.Certificate
import all AlgorithmAnalysis.Graphs.Forests.Prim.Charges
import all AlgorithmAnalysis.Graphs.Forests.Prim.Generic
import all AlgorithmAnalysis.Graphs.Forests.Prim.Optimal
import all AlgorithmAnalysis.Graphs.Forests.Prim.Program
import all AlgorithmAnalysis.Graphs.Forests.Prim.Scan
import all AlgorithmAnalysis.Graphs.Forests.SortedKruskal
import all AlgorithmAnalysis.Graphs.Matching
import all AlgorithmAnalysis.Graphs.Matching.Assignment
import all AlgorithmAnalysis.Graphs.Matching.Augment
import all AlgorithmAnalysis.Graphs.Matching.Bipartite
import all AlgorithmAnalysis.Graphs.Matching.Certificates
import all AlgorithmAnalysis.Graphs.Matching.Greedy
import all AlgorithmAnalysis.Graphs.Paths
import all AlgorithmAnalysis.Graphs.Paths.AllPairs
import all AlgorithmAnalysis.Graphs.Paths.BellmanFord
import all AlgorithmAnalysis.Graphs.Paths.Bottleneck
import all AlgorithmAnalysis.Graphs.Paths.Certificates
import all AlgorithmAnalysis.Graphs.Paths.Closure
import all AlgorithmAnalysis.Graphs.Paths.DAG
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra.Distances
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra.Dual
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra.Potential
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra.Program
import all AlgorithmAnalysis.Graphs.Paths.Dijkstra.Sources
import all AlgorithmAnalysis.Graphs.Paths.Heuristic
import all AlgorithmAnalysis.Graphs.Paths.Johnson
import all AlgorithmAnalysis.Graphs.Paths.MatrixRAM
import all AlgorithmAnalysis.Graphs.Paths.Propagation
import all AlgorithmAnalysis.Graphs.Paths.Relaxation
import all AlgorithmAnalysis.Graphs.PriorityScan
import all AlgorithmAnalysis.Graphs.PriorityScan.Charges
import all AlgorithmAnalysis.Graphs.PriorityScan.FlatArcs
import all AlgorithmAnalysis.Graphs.PriorityScan.Load
import all AlgorithmAnalysis.Graphs.PriorityScan.Model
import all AlgorithmAnalysis.Graphs.PriorityScan.Offers
import all AlgorithmAnalysis.Graphs.PriorityScan.Program
import all AlgorithmAnalysis.Graphs.PriorityScan.Row
import all AlgorithmAnalysis.Graphs.Rules
import all AlgorithmAnalysis.Graphs.Rules.EdgeList
import all AlgorithmAnalysis.Graphs.Rules.Expansion
import all AlgorithmAnalysis.Graphs.Rules.Heap
import all AlgorithmAnalysis.Graphs.Rules.Reachability
import all AlgorithmAnalysis.Graphs.Rules.Setting
import all AlgorithmAnalysis.Graphs.Tours
import all AlgorithmAnalysis.Graphs.Tours.Check
import all AlgorithmAnalysis.Graphs.Tours.Euler
import all AlgorithmAnalysis.Graphs.Tours.Hamilton
import all AlgorithmAnalysis.Graphs.Traversal
import all AlgorithmAnalysis.Graphs.Traversal.Accounting
import all AlgorithmAnalysis.Graphs.Traversal.Bucket
import all AlgorithmAnalysis.Graphs.Traversal.Connectivity
import all AlgorithmAnalysis.Graphs.Traversal.Cost
import all AlgorithmAnalysis.Graphs.Traversal.Coverage
import all AlgorithmAnalysis.Graphs.Traversal.Cycle
import all AlgorithmAnalysis.Graphs.Traversal.Elimination
import all AlgorithmAnalysis.Graphs.Traversal.Kahn
import all AlgorithmAnalysis.Graphs.Traversal.Lifting
import all AlgorithmAnalysis.Graphs.Traversal.Lowlink
import all AlgorithmAnalysis.Graphs.Traversal.Metrics
import all AlgorithmAnalysis.Graphs.Traversal.Peeling
import all AlgorithmAnalysis.Graphs.Traversal.Postorder
import all AlgorithmAnalysis.Graphs.Traversal.Rank
import all AlgorithmAnalysis.Graphs.Traversal.Reduction
import all AlgorithmAnalysis.Graphs.Traversal.Routes
import all AlgorithmAnalysis.Profile
import all AlgorithmAnalysis.Profile.Basic
import all AlgorithmAnalysis.Profile.Optimization
import all AlgorithmAnalysis.Profile.Optimization.Optimize
import all AlgorithmAnalysis.Profile.Optimization.Partition
import all AlgorithmAnalysis.Profile.Optimization.SearchBound
import all AlgorithmAnalysis.Profile.Optimization.Square
import all AlgorithmAnalysis.Profile.Outcomes
import all AlgorithmAnalysis.Profile.Prices
import all AlgorithmAnalysis.Profile.Prices.Blocks
import all AlgorithmAnalysis.Profile.Prices.Capacity
import all AlgorithmAnalysis.Profile.Prices.Compile
import all AlgorithmAnalysis.Profile.Prices.Digits
import all AlgorithmAnalysis.Profile.Prices.Minimum
import all AlgorithmAnalysis.Profile.Prices.Positional
import all AlgorithmAnalysis.Profile.Prices.Range
import all AlgorithmAnalysis.Profile.Prices.Rigidity
import all AlgorithmAnalysis.Profile.Prices.Saturation
import all AlgorithmAnalysis.Profile.Prices.Tariffs
import all AlgorithmAnalysis.Profile.Systems
import all AlgorithmAnalysis.Profile.Systems.Certificates
import all AlgorithmAnalysis.Profile.Systems.Iteration
import all AlgorithmAnalysis.Profile.Systems.Local
import all AlgorithmAnalysis.Profile.Systems.Pumping
import all AlgorithmAnalysis.Profile.Systems.Queries
import all AlgorithmAnalysis.Profile.Tests
import all AlgorithmAnalysis.Profile.Tests.Box
import all AlgorithmAnalysis.Profile.Tests.Capped
import all AlgorithmAnalysis.Profile.Tests.Chains
import all AlgorithmAnalysis.Profile.Tests.Linear
import all AlgorithmAnalysis.Profile.Tests.Probes
import all AlgorithmAnalysis.Profile.Tests.Single
import all AlgorithmAnalysis.Profile.Work
import all AlgorithmAnalysis.RAM
import all AlgorithmAnalysis.RAM.Charges
import all AlgorithmAnalysis.RAM.Compose
import all AlgorithmAnalysis.RAM.Dual
import all AlgorithmAnalysis.RAM.Fragment
import all AlgorithmAnalysis.RAM.HollowHeap
import all AlgorithmAnalysis.RAM.HollowHeap.DeleteMax
import all AlgorithmAnalysis.RAM.HollowHeap.Heap
import all AlgorithmAnalysis.RAM.HollowHeap.Program
import all AlgorithmAnalysis.RAM.HollowHeap.Rank
import all AlgorithmAnalysis.RAM.HollowHeap.Slots
import all AlgorithmAnalysis.RAM.HollowHeap.Trees
import all AlgorithmAnalysis.RAM.Lists
import all AlgorithmAnalysis.RAM.Logic
import all AlgorithmAnalysis.RAM.Loops
import all AlgorithmAnalysis.RAM.Model
import all AlgorithmAnalysis.RAM.Notation
import all AlgorithmAnalysis.RAM.Rename
import all AlgorithmAnalysis.Sequences
import all AlgorithmAnalysis.Sequences.Boundary
import all AlgorithmAnalysis.Sequences.Coding
import all AlgorithmAnalysis.Sequences.Coding.Huffman
import all AlgorithmAnalysis.Sequences.Coding.TwoQueue
import all AlgorithmAnalysis.Sequences.Frequency
import all AlgorithmAnalysis.Sequences.HeapSort
import all AlgorithmAnalysis.Sequences.MaxSegment
import all AlgorithmAnalysis.Sequences.Ordering
import all AlgorithmAnalysis.Sequences.Pattern
import all AlgorithmAnalysis.Sequences.Radix
import all AlgorithmAnalysis.Sequences.Selection
import all AlgorithmAnalysis.Sequences.Subsequence
import all Palomar.Applications.Solution
import all Palomar.Solution

/-! Source locations for theorems and algorithm definitions in the public library. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`AlgorithmAnalysis).isPrefixOf name || name == `Palomar.Solution ||
        name == `Palomar.Applications.Solution then
      for dep in data.imports do
        if (`AlgorithmAnalysis).isPrefixOf dep.module || (`Palomar).isPrefixOf dep.module then
          IO.println s!"{name}\t{dep.isExported}\t{dep.module}\timport"
      for c in data.constNames do
        if c.isInternal || isPrivateName c then continue
        let some ci := env.find? c | continue
        let kind ← match ci with
          | .thmInfo _ => pure "theorem"
          | .defnInfo _ | .opaqueInfo _ => pure "definition"
          | _ => continue
        let some ranges ← findDeclarationRanges? c | continue
        IO.println s!"{name}\t{ranges.selectionRange.pos.line}\t{c}\t{kind}"
