module
public meta import Lean.Elab.Command
import all AlgorithmAnalysis
import all AlgorithmAnalysis.Advanced
import all AlgorithmAnalysis.Advanced.AVL
import all AlgorithmAnalysis.Advanced.Aho
import all AlgorithmAnalysis.Advanced.Alias
import all AlgorithmAnalysis.Advanced.Alternating
import all AlgorithmAnalysis.Advanced.Amortized
import all AlgorithmAnalysis.Advanced.Assignment
import all AlgorithmAnalysis.Advanced.Augment
import all AlgorithmAnalysis.Advanced.BinaryProduct
import all AlgorithmAnalysis.Advanced.Blocking
import all AlgorithmAnalysis.Advanced.Blocks
import all AlgorithmAnalysis.Advanced.Bloom
import all AlgorithmAnalysis.Advanced.Blossom
import all AlgorithmAnalysis.Advanced.Boruvka
import all AlgorithmAnalysis.Advanced.Bottom
import all AlgorithmAnalysis.Advanced.Breaks
import all AlgorithmAnalysis.Advanced.Butterfly
import all AlgorithmAnalysis.Advanced.CYK
import all AlgorithmAnalysis.Advanced.Cascade
import all AlgorithmAnalysis.Advanced.Centers
import all AlgorithmAnalysis.Advanced.ChainQueries
import all AlgorithmAnalysis.Advanced.Choices
import all AlgorithmAnalysis.Advanced.Clauses
import all AlgorithmAnalysis.Advanced.Closest
import all AlgorithmAnalysis.Advanced.Coloring
import all AlgorithmAnalysis.Advanced.Compression
import all AlgorithmAnalysis.Advanced.Contraction
import all AlgorithmAnalysis.Advanced.Convolution
import all AlgorithmAnalysis.Advanced.Counters
import all AlgorithmAnalysis.Advanced.CoverSum
import all AlgorithmAnalysis.Advanced.CutValues
import all AlgorithmAnalysis.Advanced.CutsDFS
import all AlgorithmAnalysis.Advanced.DeferredAcceptance
import all AlgorithmAnalysis.Advanced.Delaunay
import all AlgorithmAnalysis.Advanced.Determinization
import all AlgorithmAnalysis.Advanced.Difference
import all AlgorithmAnalysis.Advanced.Discharge
import all AlgorithmAnalysis.Advanced.Disk
import all AlgorithmAnalysis.Advanced.Duality
import all AlgorithmAnalysis.Advanced.DueDates
import all AlgorithmAnalysis.Advanced.DynamicPath
import all AlgorithmAnalysis.Advanced.Ellipsoid
import all AlgorithmAnalysis.Advanced.EulerTrees
import all AlgorithmAnalysis.Advanced.FastTrie
import all AlgorithmAnalysis.Advanced.FastWildcard
import all AlgorithmAnalysis.Advanced.FibHeap
import all AlgorithmAnalysis.Advanced.FirstFit
import all AlgorithmAnalysis.Advanced.Five
import all AlgorithmAnalysis.Advanced.FlowChoice
import all AlgorithmAnalysis.Advanced.FlowPieces
import all AlgorithmAnalysis.Advanced.Frechet
import all AlgorithmAnalysis.Advanced.Freivalds
import all AlgorithmAnalysis.Advanced.Funnel
import all AlgorithmAnalysis.Advanced.Fusion
import all AlgorithmAnalysis.Advanced.GameTable
import all AlgorithmAnalysis.Advanced.Hanoi
import all AlgorithmAnalysis.Advanced.Hashing
import all AlgorithmAnalysis.Advanced.HeapBuild
import all AlgorithmAnalysis.Advanced.HeapPaths
import all AlgorithmAnalysis.Advanced.Heavy
import all AlgorithmAnalysis.Advanced.HeldKarp
import all AlgorithmAnalysis.Advanced.Hirschberg
import all AlgorithmAnalysis.Advanced.Hyperplane
import all AlgorithmAnalysis.Advanced.Identity
import all AlgorithmAnalysis.Advanced.ImplicationIndex
import all AlgorithmAnalysis.Advanced.Incremental
import all AlgorithmAnalysis.Advanced.Indegree
import all AlgorithmAnalysis.Advanced.InfiniteFlow
import all AlgorithmAnalysis.Advanced.Inversions
import all AlgorithmAnalysis.Advanced.Isolation
import all AlgorithmAnalysis.Advanced.KDTree
import all AlgorithmAnalysis.Advanced.Karatsuba
import all AlgorithmAnalysis.Advanced.Kasai
import all AlgorithmAnalysis.Advanced.Knuth
import all AlgorithmAnalysis.Advanced.Layered
import all AlgorithmAnalysis.Advanced.LoopOrder
import all AlgorithmAnalysis.Advanced.MaxCut
import all AlgorithmAnalysis.Advanced.MetricTours
import all AlgorithmAnalysis.Advanced.MinHash
import all AlgorithmAnalysis.Advanced.Multiway
import all AlgorithmAnalysis.Advanced.NutsBolts
import all AlgorithmAnalysis.Advanced.Ordered
import all AlgorithmAnalysis.Advanced.Paging
import all AlgorithmAnalysis.Advanced.Pairing
import all AlgorithmAnalysis.Advanced.PathPhases
import all AlgorithmAnalysis.Advanced.PerfectHash
import all AlgorithmAnalysis.Advanced.Persistence
import all AlgorithmAnalysis.Advanced.PivotCube
import all AlgorithmAnalysis.Advanced.PlanarHull
import all AlgorithmAnalysis.Advanced.Polygon
import all AlgorithmAnalysis.Advanced.PrefixOrder
import all AlgorithmAnalysis.Advanced.Primality
import all AlgorithmAnalysis.Advanced.Probing
import all AlgorithmAnalysis.Advanced.Product
import all AlgorithmAnalysis.Advanced.Projection
import all AlgorithmAnalysis.Advanced.QueuePaths
import all AlgorithmAnalysis.Advanced.QuickLimit
import all AlgorithmAnalysis.Advanced.QuickMean
import all AlgorithmAnalysis.Advanced.QuickTail
import all AlgorithmAnalysis.Advanced.Rebuild
import all AlgorithmAnalysis.Advanced.RedBlack
import all AlgorithmAnalysis.Advanced.Regex
import all AlgorithmAnalysis.Advanced.Reopening
import all AlgorithmAnalysis.Advanced.Resample
import all AlgorithmAnalysis.Advanced.Reservoir
import all AlgorithmAnalysis.Advanced.Rounding
import all AlgorithmAnalysis.Advanced.SampleForest
import all AlgorithmAnalysis.Advanced.SampleSelect
import all AlgorithmAnalysis.Advanced.ScalePaths
import all AlgorithmAnalysis.Advanced.ScaledPacking
import all AlgorithmAnalysis.Advanced.Scheduling
import all AlgorithmAnalysis.Advanced.Sequence23
import all AlgorithmAnalysis.Advanced.Sequential
import all AlgorithmAnalysis.Advanced.SetCover
import all AlgorithmAnalysis.Advanced.Shifts
import all AlgorithmAnalysis.Advanced.Skip
import all AlgorithmAnalysis.Advanced.Smawk
import all AlgorithmAnalysis.Advanced.SparseFlow
import all AlgorithmAnalysis.Advanced.StaticMin
import all AlgorithmAnalysis.Advanced.Steiner
import all AlgorithmAnalysis.Advanced.Strassen
import all AlgorithmAnalysis.Advanced.Strip
import all AlgorithmAnalysis.Advanced.Succinct
import all AlgorithmAnalysis.Advanced.SuffixIndex
import all AlgorithmAnalysis.Advanced.Sweep
import all AlgorithmAnalysis.Advanced.Tables
import all AlgorithmAnalysis.Advanced.Tape
import all AlgorithmAnalysis.Advanced.Tarjan
import all AlgorithmAnalysis.Advanced.Taxicab
import all AlgorithmAnalysis.Advanced.Treap
import all AlgorithmAnalysis.Advanced.TreeSpace
import all AlgorithmAnalysis.Advanced.TwoTables
import all AlgorithmAnalysis.Advanced.UnitNetwork
import all AlgorithmAnalysis.Advanced.Universe
import all AlgorithmAnalysis.Advanced.Weights
import all AlgorithmAnalysis.Arithmetic
import all AlgorithmAnalysis.Arithmetic.Bezout
import all AlgorithmAnalysis.Arithmetic.BitCounts
import all AlgorithmAnalysis.Arithmetic.Euclid
import all AlgorithmAnalysis.Arithmetic.Factorials
import all AlgorithmAnalysis.Arithmetic.Fibonacci
import all AlgorithmAnalysis.Arithmetic.FloorSum
import all AlgorithmAnalysis.Arithmetic.Mask
import all AlgorithmAnalysis.Arithmetic.Power
import all AlgorithmAnalysis.Arithmetic.Roots
import all AlgorithmAnalysis.Arithmetic.Sieve
import all AlgorithmAnalysis.Core
import all AlgorithmAnalysis.Core.Aggregate
import all AlgorithmAnalysis.Core.Assign
import all AlgorithmAnalysis.Core.Binary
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
import all AlgorithmAnalysis.DataStructures.BinaryHeap
import all AlgorithmAnalysis.DataStructures.Deque
import all AlgorithmAnalysis.DataStructures.Distinct
import all AlgorithmAnalysis.DataStructures.Fenwick
import all AlgorithmAnalysis.DataStructures.FenwickGrid
import all AlgorithmAnalysis.DataStructures.FenwickOrder
import all AlgorithmAnalysis.DataStructures.HeapBounds
import all AlgorithmAnalysis.DataStructures.LazyRange
import all AlgorithmAnalysis.DataStructures.Leftist
import all AlgorithmAnalysis.DataStructures.LiChao
import all AlgorithmAnalysis.DataStructures.LinkedList
import all AlgorithmAnalysis.DataStructures.Queue
import all AlgorithmAnalysis.DataStructures.RangeIndex
import all AlgorithmAnalysis.DataStructures.RangeSums
import all AlgorithmAnalysis.DataStructures.Rectangle
import all AlgorithmAnalysis.DataStructures.Reroot
import all AlgorithmAnalysis.DataStructures.SearchTree
import all AlgorithmAnalysis.DataStructures.SegmentBoundary
import all AlgorithmAnalysis.DataStructures.SegmentTree
import all AlgorithmAnalysis.DataStructures.SparseTable
import all AlgorithmAnalysis.DataStructures.Subtree
import all AlgorithmAnalysis.DataStructures.Traversal
import all AlgorithmAnalysis.DataStructures.TreeMatching
import all AlgorithmAnalysis.DataStructures.TreeMetrics
import all AlgorithmAnalysis.DataStructures.Trie
import all AlgorithmAnalysis.DynamicProgramming
import all AlgorithmAnalysis.DynamicProgramming.Attendance
import all AlgorithmAnalysis.DynamicProgramming.Bounded
import all AlgorithmAnalysis.DynamicProgramming.Candies
import all AlgorithmAnalysis.DynamicProgramming.Change
import all AlgorithmAnalysis.DynamicProgramming.CommonSubstring
import all AlgorithmAnalysis.DynamicProgramming.Cutting
import all AlgorithmAnalysis.DynamicProgramming.Digits
import all AlgorithmAnalysis.DynamicProgramming.Fractional
import all AlgorithmAnalysis.DynamicProgramming.Grid
import all AlgorithmAnalysis.DynamicProgramming.GridPaths
import all AlgorithmAnalysis.DynamicProgramming.Grundy
import all AlgorithmAnalysis.DynamicProgramming.Intervals
import all AlgorithmAnalysis.DynamicProgramming.MatrixChain
import all AlgorithmAnalysis.DynamicProgramming.Packing
import all AlgorithmAnalysis.DynamicProgramming.Palindrome
import all AlgorithmAnalysis.DynamicProgramming.Pascal
import all AlgorithmAnalysis.DynamicProgramming.Removal
import all AlgorithmAnalysis.DynamicProgramming.Rooms
import all AlgorithmAnalysis.DynamicProgramming.Scheduling
import all AlgorithmAnalysis.Graphs
import all AlgorithmAnalysis.Graphs.Checked
import all AlgorithmAnalysis.Graphs.Constraints
import all AlgorithmAnalysis.Graphs.Constraints.Clauses
import all AlgorithmAnalysis.Graphs.Constraints.Coloring
import all AlgorithmAnalysis.Graphs.Constraints.Exact
import all AlgorithmAnalysis.Graphs.Constraints.Forward
import all AlgorithmAnalysis.Graphs.Constraints.Horn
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
import all AlgorithmAnalysis.Graphs.Forests.QuickFind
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
import all AlgorithmAnalysis.Graphs.Paths.Discount
import all AlgorithmAnalysis.Graphs.Paths.Heuristic
import all AlgorithmAnalysis.Graphs.Paths.Johnson
import all AlgorithmAnalysis.Graphs.Paths.MatrixRAM
import all AlgorithmAnalysis.Graphs.Paths.Propagation
import all AlgorithmAnalysis.Graphs.Paths.Relaxation
import all AlgorithmAnalysis.Graphs.Paths.Topological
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
import all AlgorithmAnalysis.Graphs.Traversal.Flood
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
import all AlgorithmAnalysis.Sequences.ArrayHeapSort
import all AlgorithmAnalysis.Sequences.Boundary
import all AlgorithmAnalysis.Sequences.Capacity
import all AlgorithmAnalysis.Sequences.Coding
import all AlgorithmAnalysis.Sequences.Coding.Huffman
import all AlgorithmAnalysis.Sequences.Coding.RunLength
import all AlgorithmAnalysis.Sequences.Coding.TwoQueue
import all AlgorithmAnalysis.Sequences.Coordinates
import all AlgorithmAnalysis.Sequences.Delimiters
import all AlgorithmAnalysis.Sequences.Distribution
import all AlgorithmAnalysis.Sequences.Enumeration
import all AlgorithmAnalysis.Sequences.Flag
import all AlgorithmAnalysis.Sequences.Frequency
import all AlgorithmAnalysis.Sequences.Gondola
import all AlgorithmAnalysis.Sequences.HeapSort
import all AlgorithmAnalysis.Sequences.Increasing
import all AlgorithmAnalysis.Sequences.Majority
import all AlgorithmAnalysis.Sequences.Manacher
import all AlgorithmAnalysis.Sequences.MaxSegment
import all AlgorithmAnalysis.Sequences.Mo
import all AlgorithmAnalysis.Sequences.MoGrid
import all AlgorithmAnalysis.Sequences.MonotoneWindow
import all AlgorithmAnalysis.Sequences.Neighbors
import all AlgorithmAnalysis.Sequences.Ordering
import all AlgorithmAnalysis.Sequences.Pattern
import all AlgorithmAnalysis.Sequences.Postfix
import all AlgorithmAnalysis.Sequences.Prefixes
import all AlgorithmAnalysis.Sequences.Radix
import all AlgorithmAnalysis.Sequences.Selection
import all AlgorithmAnalysis.Sequences.ShellSort
import all AlgorithmAnalysis.Sequences.StringSort
import all AlgorithmAnalysis.Sequences.Subsequence
import all AlgorithmAnalysis.Sequences.SubsetSum
import all AlgorithmAnalysis.Sequences.Substring
import all AlgorithmAnalysis.Sequences.TwoPointers
import all AlgorithmAnalysis.Sequences.Windows
import all AlgorithmAnalysis.Sequences.ZAlgorithm
import all Palomar.Applications.Solution
import all Palomar.Solution

/-! # Axiom audit of the library and Palomar proofs -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`AlgorithmAnalysis).isPrefixOf name || name == `Palomar.Solution ||
        name == `Palomar.Applications.Solution then
      for c in data.constNames do
        let axioms ← liftCoreM <| collectAxioms c
        unless axioms.all allowed.contains do
          throwError m!"{name} declaration {c} uses {axioms}"

#print axioms AlgorithmAnalysis.Prim.prim_optimal
#print axioms AlgorithmAnalysis.Prim.log_budget
#print axioms AlgorithmAnalysis.Repair.sharp
#print axioms AlgorithmAnalysis.Repair.forced
#print axioms AlgorithmAnalysis.Repair.sufficient
#print axioms AlgorithmAnalysis.RAM.HollowHeap.heapDeleteMax_spec
#print axioms AlgorithmAnalysis.RAM.HollowHeap.heapIncrease_spec
#print axioms AlgorithmAnalysis.RAM.runs_unique
#print axioms AlgorithmAnalysis.Charges.transfer
#print axioms AlgorithmAnalysis.Charges.erase
#print axioms AlgorithmAnalysis.Charges.prim_peak
#print axioms AlgorithmAnalysis.Charges.cut_peaks
#print axioms AlgorithmAnalysis.Charges.prim_fine
#print axioms AlgorithmAnalysis.Multi.sharp
#print axioms AlgorithmAnalysis.Engine.generic_time
#print axioms AlgorithmAnalysis.Engine.generic_prim
#print axioms AlgorithmAnalysis.Dual.run
#print axioms AlgorithmAnalysis.Dijkstra.seeded
#print axioms AlgorithmAnalysis.Dijkstra.flat_edge
#print axioms AlgorithmAnalysis.Dijkstra.verified
#print axioms AlgorithmAnalysis.Dijkstra.potential
#print axioms AlgorithmAnalysis.FlatArcs.Graph.phase
#print axioms AlgorithmAnalysis.FlatArcs.Graph.symmetric_iff
#print axioms AlgorithmAnalysis.SW.verified
#print axioms AlgorithmAnalysis.Charges.rule_peaks
#print axioms AlgorithmAnalysis.Charges.stoerWagner_peak
#print axioms AlgorithmAnalysis.Charges.dijkstra_peak
#print axioms AlgorithmAnalysis.Charges.generic_fine
#print axioms AlgorithmAnalysis.Charges.sw_fine
#print axioms AlgorithmAnalysis.Charges.dijkstra_fine
#print axioms AlgorithmAnalysis.Bucket.verified
#print axioms AlgorithmAnalysis.Search.reach_iff
#print axioms AlgorithmAnalysis.Search.cycle_iff
#print axioms AlgorithmAnalysis.Search.Topo.acyclic
#print axioms AlgorithmAnalysis.Search.odd
#print axioms AlgorithmAnalysis.Search.conflict
#print axioms AlgorithmAnalysis.Search.scc_verified
#print axioms AlgorithmAnalysis.Lowlink.correct
#print axioms AlgorithmAnalysis.Lowlink.solve
#print axioms AlgorithmAnalysis.Closure.verified
#print axioms AlgorithmAnalysis.Closure.sound
#print axioms AlgorithmAnalysis.Closure.apsp
#print axioms AlgorithmAnalysis.Forest.minimum
#print axioms AlgorithmAnalysis.Forest.optimal
#print axioms AlgorithmAnalysis.Forest.solve
#print axioms AlgorithmAnalysis.Flow.duality
#print axioms AlgorithmAnalysis.Flow.verified
#print axioms AlgorithmAnalysis.Flow.chain_bound
#print axioms AlgorithmAnalysis.Flow.certified
#print axioms AlgorithmAnalysis.Assignment.verified
#print axioms AlgorithmAnalysis.Matching.odd
#print axioms AlgorithmAnalysis.Matching.duality
#print axioms AlgorithmAnalysis.Matching.verified
#print axioms AlgorithmAnalysis.Measured.eliminate_bound
#print axioms AlgorithmAnalysis.Measured.tabulate_uniform
#print axioms AlgorithmAnalysis.Measured.any_spec
#print axioms AlgorithmAnalysis.Measured.filter_spec
#print axioms AlgorithmAnalysis.Measured.filterSet_exact
#print axioms AlgorithmAnalysis.Measured.filterSet_uniform
#print axioms AlgorithmAnalysis.Measured.tabulate_exact
#print axioms AlgorithmAnalysis.Measured.materialize_exact
#print axioms AlgorithmAnalysis.Measured.matrix_exact
#print axioms AlgorithmAnalysis.Search.Kahn.measured_spec
#print axioms AlgorithmAnalysis.Search.Kahn.measured_sharp
#print axioms AlgorithmAnalysis.Search.Core.numbers_spec
#print axioms AlgorithmAnalysis.Search.metrics_spec
#print axioms AlgorithmAnalysis.Search.measuredCycle_spec
#print axioms AlgorithmAnalysis.Bounds.traverse_reached
#print axioms AlgorithmAnalysis.Bounds.traverse_spec
#print axioms AlgorithmAnalysis.Bounds.longestPass_exact
#print axioms AlgorithmAnalysis.Bounds.checkRow_spec
#print axioms AlgorithmAnalysis.Bottleneck.measuredWidest_spec
#print axioms AlgorithmAnalysis.Bottleneck.measuredMinimax_spec
#print axioms AlgorithmAnalysis.Routes.measuredThrough_spec
#print axioms AlgorithmAnalysis.Lowlink.byDeletion_exact
#print axioms AlgorithmAnalysis.Closure.measuredFloyd_exact
#print axioms AlgorithmAnalysis.Forest.measuredKruskal_exact
#print axioms AlgorithmAnalysis.Matching.measuredGreedy_exact
#print axioms AlgorithmAnalysis.Coloring.measuredFirstFit_exact
#print axioms AlgorithmAnalysis.Coloring.measuredIndependent_exact
#print axioms AlgorithmAnalysis.Huffman.measuredDecode_spec
#print axioms AlgorithmAnalysis.Bucket.work
#print axioms AlgorithmAnalysis.Flow.route_spec
#print axioms AlgorithmAnalysis.Flow.increase
#print axioms AlgorithmAnalysis.Flow.edmonds_karp
#print axioms AlgorithmAnalysis.Flow.maxFlow
#print axioms AlgorithmAnalysis.Total.best_spec
#print axioms AlgorithmAnalysis.Total.color
#print axioms AlgorithmAnalysis.Total.sat
#print axioms AlgorithmAnalysis.Total.topo
#print axioms AlgorithmAnalysis.Total.euler
#print axioms AlgorithmAnalysis.Total.matching
#print axioms AlgorithmAnalysis.Total.assignment
#print axioms AlgorithmAnalysis.Total.pairCut
#print axioms AlgorithmAnalysis.MatrixRAM.kernel
#print axioms AlgorithmAnalysis.MatrixRAM.filled
#print axioms AlgorithmAnalysis.MatrixRAM.verified
#print axioms AlgorithmAnalysis.Search.closure_iff
#print axioms AlgorithmAnalysis.Search.number_iff
#print axioms AlgorithmAnalysis.Search.number_mono
#print axioms AlgorithmAnalysis.Search.sorted_iff
#print axioms AlgorithmAnalysis.Search.valuation_model
#print axioms AlgorithmAnalysis.Search.model_iff
#print axioms AlgorithmAnalysis.Search.paint_proper
#print axioms AlgorithmAnalysis.Search.proper_iff
#print axioms AlgorithmAnalysis.Search.holds_iff
#print axioms AlgorithmAnalysis.Search.restrict_model
#print axioms AlgorithmAnalysis.Search.satisfiable_iff
#print axioms AlgorithmAnalysis.Search.encode_iff
#print axioms AlgorithmAnalysis.Total.clauses
#print axioms AlgorithmAnalysis.Search.closure_work
#print axioms AlgorithmAnalysis.Measured.amortized
#print axioms AlgorithmAnalysis.Bounds.Expansion.run_spec
#print axioms AlgorithmAnalysis.Bounds.Expansion.pending_eq
#print axioms AlgorithmAnalysis.Measured.batch_spec
#print axioms AlgorithmAnalysis.Bounds.Represents.query_spec
#print axioms AlgorithmAnalysis.Bounds.simpleGraph_spec
#print axioms AlgorithmAnalysis.Bounds.Invariant.run
#print axioms AlgorithmAnalysis.Bounds.Invariant.fine
#print axioms AlgorithmAnalysis.Bounds.traverse_ledger
#print axioms AlgorithmAnalysis.Bounds.dag_spec
#print axioms AlgorithmAnalysis.Bounds.signed_spec
#print axioms AlgorithmAnalysis.Bounds.pricedSigned_exact
#print axioms AlgorithmAnalysis.Bounds.pricedSigned_spec
#print axioms AlgorithmAnalysis.Propagation.verified
#print axioms AlgorithmAnalysis.Propagation.reachable
#print axioms AlgorithmAnalysis.Search.closure_work_eq_iff
#print axioms AlgorithmAnalysis.Search.kahn_iff
#print axioms AlgorithmAnalysis.Search.kahn_blocked
#print axioms AlgorithmAnalysis.Search.reduction_path_iff
#print axioms AlgorithmAnalysis.Search.reduction_minimal
#print axioms AlgorithmAnalysis.Search.kCore_spec
#print axioms AlgorithmAnalysis.Search.coreNumber_iff
#print axioms AlgorithmAnalysis.Search.degeneracy_le_iff
#print axioms AlgorithmAnalysis.Search.distance_le_iff
#print axioms AlgorithmAnalysis.Search.diameter_le_twice_radius
#print axioms AlgorithmAnalysis.Closure.bellmanFord_exact
#print axioms AlgorithmAnalysis.Closure.bellmanFord_cycle_iff
#print axioms AlgorithmAnalysis.Closure.floyd_neg_iff
#print axioms AlgorithmAnalysis.Closure.dagShortest_exact
#print axioms AlgorithmAnalysis.Closure.dagLongest_spec
#print axioms AlgorithmAnalysis.Closure.potential_feasible_iff
#print axioms AlgorithmAnalysis.Bottleneck.widest_iff
#print axioms AlgorithmAnalysis.Bottleneck.minimax_iff
#print axioms AlgorithmAnalysis.Bottleneck.separating_cut
#print axioms AlgorithmAnalysis.Matching.greedy_spec
#print axioms AlgorithmAnalysis.Coloring.firstFit_spec
#print axioms AlgorithmAnalysis.Coloring.independent_spec
#print axioms AlgorithmAnalysis.Measured.cheaper_spec
#print axioms AlgorithmAnalysis.Measured.batch_uniform
#print axioms AlgorithmAnalysis.Bounds.all_prices
#print axioms AlgorithmAnalysis.Profile.contextual_raw
#print axioms AlgorithmAnalysis.Profile.measuredPrune_exact
#print axioms AlgorithmAnalysis.Profile.measuredSequence_exact
#print axioms AlgorithmAnalysis.Profile.measuredCode_exact
#print axioms AlgorithmAnalysis.Profile.measuredRates_exact
#print axioms AlgorithmAnalysis.Profile.chain_cover_iff
#print axioms AlgorithmAnalysis.Profile.fee_minimum
#print axioms AlgorithmAnalysis.Profile.fee_bits
#print axioms AlgorithmAnalysis.Profile.Blocks.test_spec
#print axioms AlgorithmAnalysis.Profile.limited_iff
#print axioms AlgorithmAnalysis.Profile.Saturated.affine
#print axioms AlgorithmAnalysis.Profile.Partition.finite_search
#print axioms AlgorithmAnalysis.Profile.Partition.ceiling_spec
#print axioms AlgorithmAnalysis.Profile.Network.classify_spec
#print axioms AlgorithmAnalysis.Profile.Network.peak_spec
#print axioms AlgorithmAnalysis.Profile.Square.frontier
#print axioms AlgorithmAnalysis.EdgeList.batch_spec
#print axioms AlgorithmAnalysis.Postorder.forest_spec
#print axioms AlgorithmAnalysis.Postorder.kosaraju_spec
#print axioms AlgorithmAnalysis.Postorder.sat_spec
#print axioms AlgorithmAnalysis.Postorder.extendModel_nearest
#print axioms AlgorithmAnalysis.Routes.shortest_least
#print axioms AlgorithmAnalysis.Lifting.lca_spec
#print axioms AlgorithmAnalysis.Setting.astar_spec
#print axioms AlgorithmAnalysis.AllPairs.johnson_spec
#print axioms AlgorithmAnalysis.SortedForest.kruskal_spec
#print axioms AlgorithmAnalysis.Tours.euler_iff
#print axioms AlgorithmAnalysis.Frequency.adaptive_spec
#print axioms AlgorithmAnalysis.Frequency.cheaper_index
#print axioms AlgorithmAnalysis.Ordering.insertion_adaptive
#print axioms AlgorithmAnalysis.Ordering.mergeSort_comparisons
#print axioms AlgorithmAnalysis.Ordering.quickSort_increasing
#print axioms AlgorithmAnalysis.Ordering.selectK_spec
#print axioms AlgorithmAnalysis.Radix.Stable.eq_mergeSort
#print axioms AlgorithmAnalysis.Pattern.kmp_worst_attained
#print axioms AlgorithmAnalysis.Subsequence.lis_spec
#print axioms AlgorithmAnalysis.Huffman.huffman_prefix_optimal
#print axioms AlgorithmAnalysis.Huffman.TwoQueue.sorted_sharp
#print axioms AlgorithmAnalysis.Queue.worst_iff
#print axioms AlgorithmAnalysis.SearchTree.balance_spec
#print axioms AlgorithmAnalysis.RangeIndex.read_map
#print axioms AlgorithmAnalysis.MaxSegment.kadane_spec
#print axioms AlgorithmAnalysis.MaxSegment.nonempty_spec
#print axioms AlgorithmAnalysis.MaxSegment.conventions
#print axioms AlgorithmAnalysis.MaxSegment.query_spec
#print axioms AlgorithmAnalysis.MaxSegment.replace_spec
#print axioms AlgorithmAnalysis.SegmentTree.query_worst
#print axioms AlgorithmAnalysis.Leftist.Heap.meld_sharp
#print axioms AlgorithmAnalysis.Disjoint.Valid.compress_spec
#print axioms AlgorithmAnalysis.Measured.layers_uniform
#print axioms AlgorithmAnalysis.Pascal.savings
#print axioms AlgorithmAnalysis.Measured.fill_rel
#print axioms AlgorithmAnalysis.Measured.fill_exact
#print axioms AlgorithmAnalysis.Measured.fill_spec
#print axioms AlgorithmAnalysis.Minimize.run_spec
#print axioms AlgorithmAnalysis.Minimize.Optimal.transfer
#print axioms AlgorithmAnalysis.Minimize.Optimal.le
#print axioms AlgorithmAnalysis.Minimize.Optimal.none_iff
#print axioms AlgorithmAnalysis.Cutting.solve_spec
#print axioms AlgorithmAnalysis.Cutting.no_fill_iff
#print axioms AlgorithmAnalysis.Cutting.change_spec
#print axioms AlgorithmAnalysis.Cutting.rod_spec
#print axioms AlgorithmAnalysis.Cutting.rod_none
#print axioms AlgorithmAnalysis.MatrixChain.solve_spec
#print axioms AlgorithmAnalysis.MatrixChain.optimize_spec
#print axioms AlgorithmAnalysis.Grid.edit_triangle
#print axioms AlgorithmAnalysis.Packing.pack_spec
#print axioms AlgorithmAnalysis.Scheduling.solve_sharp
#print axioms AlgorithmAnalysis.Assign.Problem.solve_spec
#print axioms CostChallenge.exposure
#print axioms CostChallenge.width
#print axioms CostChallenge.fixed
#print axioms CostChallenge.contexts
#print axioms CostChallenge.linear
#print axioms CostChallenge.capped
#print axioms CostChallenge.least
#print axioms CostChallenge.magnitude
#print axioms CostChallenge.prices
#print axioms CostChallenge.limited
#print axioms CostChallenge.extremes
#print axioms CostChallenge.tradeoff
#print axioms CostChallenge.saturation
#print axioms CostChallenge.rigidity
#print axioms CostChallenge.ranked
#print axioms CostChallenge.shortRanks
#print axioms CostChallenge.horizons
#print axioms ApplicationChallenge.multisource
#print axioms ApplicationChallenge.globalCut
#print axioms ApplicationChallenge.simpleRepair
#print axioms ApplicationChallenge.parallelRepair
#print axioms ApplicationChallenge.traversal
#print axioms ApplicationChallenge.components
#print axioms ApplicationChallenge.closureCost
#print axioms ApplicationChallenge.blocked
#print axioms ApplicationChallenge.matrixTime
#print axioms ApplicationChallenge.signedPaths
#print axioms ApplicationChallenge.johnsonPotential
#print axioms ApplicationChallenge.kruskal
#print axioms ApplicationChallenge.shortestAugmentations
#print axioms ApplicationChallenge.matchingBound
#print axioms ApplicationChallenge.greedyPair
#print axioms ApplicationChallenge.amortized
#print axioms AlgorithmAnalysis.RangeSums.Table.query_spec
#print axioms AlgorithmAnalysis.RangeSums.Difference.rangeAdd_spec
#print axioms AlgorithmAnalysis.Fenwick.build_spec
#print axioms AlgorithmAnalysis.Fenwick.Represents.query_spec
#print axioms AlgorithmAnalysis.Fenwick.Represents.add_spec
#print axioms AlgorithmAnalysis.Fenwick.Pending.point_spec

#print axioms AlgorithmAnalysis.Neighbors.scan_spec
#print axioms AlgorithmAnalysis.Neighbors.nearest_sharp
#print axioms AlgorithmAnalysis.Neighbors.stockSpans_spec
#print axioms AlgorithmAnalysis.Windows.aggregate_spec
#print axioms AlgorithmAnalysis.Windows.minima_spec
#print axioms AlgorithmAnalysis.Windows.maxima_spec
#print axioms AlgorithmAnalysis.TwoPointers.pairSum_spec
#print axioms AlgorithmAnalysis.TwoPointers.threeSum_spec
#print axioms AlgorithmAnalysis.TwoPointers.threeSum_cost

#print axioms AlgorithmAnalysis.ShellSort.pass_spec
#print axioms AlgorithmAnalysis.ShellSort.sortWith_spec
#print axioms AlgorithmAnalysis.ShellSort.sort_spec
#print axioms AlgorithmAnalysis.Flag.partition_spec
#print axioms AlgorithmAnalysis.Flag.quickSort_spec
#print axioms AlgorithmAnalysis.Flag.uniform
#print axioms AlgorithmAnalysis.Distribution.countingSort_spec
#print axioms AlgorithmAnalysis.Distribution.bucketSort_spec

#print axioms AlgorithmAnalysis.Trie.lookup_spec
#print axioms AlgorithmAnalysis.Trie.insert_spec
#print axioms AlgorithmAnalysis.Trie.erase_spec
#print axioms AlgorithmAnalysis.Trie.longest_spec

#print axioms AlgorithmAnalysis.Substring.naive_spec
#print axioms AlgorithmAnalysis.Substring.boyerMoore_spec
#print axioms AlgorithmAnalysis.Substring.boyerMoore_disjoint

#print axioms AlgorithmAnalysis.RunLength.encode_spec
#print axioms AlgorithmAnalysis.RunLength.decode_spec
#print axioms AlgorithmAnalysis.RunLength.Canonical.unique

#print axioms AlgorithmAnalysis.Rooms.depth_bound
#print axioms AlgorithmAnalysis.Rooms.partition_spec
#print axioms AlgorithmAnalysis.Rooms.repeated
#print axioms AlgorithmAnalysis.Rooms.schedule_spec

#print axioms AlgorithmAnalysis.Delimiters.check_spec
#print axioms AlgorithmAnalysis.Postfix.eval_spec
#print axioms AlgorithmAnalysis.Postfix.eval_code

#print axioms AlgorithmAnalysis.Traversal.visit_spec
#print axioms AlgorithmAnalysis.Traversal.inorder_spec
#print axioms AlgorithmAnalysis.Traversal.levelOrder_spec

#print axioms AlgorithmAnalysis.Topological.evaluate_spec
#print axioms AlgorithmAnalysis.Topological.mem_routes
#print axioms AlgorithmAnalysis.Topological.routes_nodup
#print axioms AlgorithmAnalysis.Topological.count_spec
#print axioms AlgorithmAnalysis.Topological.criticalPath_spec
#print axioms AlgorithmAnalysis.Topological.makespan_spec

#print axioms AlgorithmAnalysis.CommonSubstring.solve_spec
#print axioms AlgorithmAnalysis.Intervals.Local.solve_spec
#print axioms AlgorithmAnalysis.Palindrome.longest_spec
#print axioms AlgorithmAnalysis.Palindrome.shortest_spec
#print axioms AlgorithmAnalysis.Palindrome.edit_counts
#print axioms AlgorithmAnalysis.Removal.score_spec

#print axioms AlgorithmAnalysis.GridPaths.distinct
#print axioms AlgorithmAnalysis.GridPaths.count_spec
#print axioms AlgorithmAnalysis.GridPaths.best_spec

#print axioms AlgorithmAnalysis.BinaryHeap.sift_spec
#print axioms AlgorithmAnalysis.BinaryHeap.build_spec
#print axioms AlgorithmAnalysis.BinaryHeap.insert_spec
#print axioms AlgorithmAnalysis.BinaryHeap.extract_spec

#print axioms AlgorithmAnalysis.BinaryHeap.sort_spec
#print axioms AlgorithmAnalysis.BinaryHeap.agrees

#print axioms AlgorithmAnalysis.QuickFind.build_spec
#print axioms AlgorithmAnalysis.QuickFind.connected_spec
#print axioms AlgorithmAnalysis.QuickFind.agrees

#print axioms AlgorithmAnalysis.Euclid.compute_spec
#print axioms AlgorithmAnalysis.Euclid.threshold
#print axioms AlgorithmAnalysis.Euclid.consecutive
#print axioms AlgorithmAnalysis.Euclid.worst_case
#print axioms AlgorithmAnalysis.Fibonacci.pair_spec
#print axioms AlgorithmAnalysis.Fibonacci.fast_spec
#print axioms AlgorithmAnalysis.Power.linear_spec
#print axioms AlgorithmAnalysis.Power.binary_spec
#print axioms AlgorithmAnalysis.Power.products_bounds
#print axioms AlgorithmAnalysis.Power.compare
#print axioms AlgorithmAnalysis.Power.single_bit
#print axioms AlgorithmAnalysis.Power.all_bits

#print axioms AlgorithmAnalysis.ZAlgorithm.build_spec
#print axioms AlgorithmAnalysis.ZAlgorithm.sharp
#print axioms AlgorithmAnalysis.ZAlgorithm.occurrences_spec
#print axioms AlgorithmAnalysis.ZAlgorithm.agrees_kmp
#print axioms AlgorithmAnalysis.ZAlgorithm.periods_spec

#print axioms AlgorithmAnalysis.Increasing.build_spec
#print axioms AlgorithmAnalysis.Increasing.recover_spec
#print axioms AlgorithmAnalysis.Increasing.recover_bound

#print axioms AlgorithmAnalysis.LinkedList.append_spec
#print axioms AlgorithmAnalysis.LinkedList.byAppend_spec
#print axioms AlgorithmAnalysis.LinkedList.reverse_spec
#print axioms AlgorithmAnalysis.LinkedList.savings
#print axioms AlgorithmAnalysis.LinkedList.middle_spec
#print axioms AlgorithmAnalysis.LinkedList.fromEnd_spec

#print axioms AlgorithmAnalysis.Windows.reduce_append
#print axioms AlgorithmAnalysis.Windows.reduce_min
#print axioms AlgorithmAnalysis.Windows.reduce_max

#print axioms AlgorithmAnalysis.SparseTable.overlap
#print axioms AlgorithmAnalysis.SparseTable.build_spec
#print axioms AlgorithmAnalysis.SparseTable.storage
#print axioms AlgorithmAnalysis.SparseTable.Represents.query_spec
#print axioms AlgorithmAnalysis.SparseTable.range_min
#print axioms AlgorithmAnalysis.SparseTable.range_max

#print axioms AlgorithmAnalysis.Search.Kahn.Spec.blocked
#print axioms AlgorithmAnalysis.Search.Kahn.Spec.unique
#print axioms AlgorithmAnalysis.Search.Kahn.Spec.topo_iff

#print axioms AlgorithmAnalysis.Indegree.account
#print axioms AlgorithmAnalysis.Indegree.linear
#print axioms AlgorithmAnalysis.Indegree.tight_iff
#print axioms AlgorithmAnalysis.Indegree.topo_iff

#print axioms AlgorithmAnalysis.Tarjan.tarjan

#print axioms AlgorithmAnalysis.Majority.survivor
#print axioms AlgorithmAnalysis.Majority.solve_iff
#print axioms AlgorithmAnalysis.Majority.solve_spec
#print axioms AlgorithmAnalysis.Majority.sharp

#print axioms AlgorithmAnalysis.TreeMetrics.heightScan_spec
#print axioms AlgorithmAnalysis.TreeMetrics.measure_spec
#print axioms AlgorithmAnalysis.TreeMetrics.diameter_spec
#print axioms AlgorithmAnalysis.TreeMetrics.rescan_exact
#print axioms AlgorithmAnalysis.TreeMetrics.rescan_sharp

#print axioms AlgorithmAnalysis.StringSort.msd_spec
#print axioms AlgorithmAnalysis.StringSort.eq_mergeSort
#print axioms AlgorithmAnalysis.StringSort.sharp

#print axioms AlgorithmAnalysis.Change.ordered_spec
#print axioms AlgorithmAnalysis.Change.ordered_exact
#print axioms AlgorithmAnalysis.Change.unordered_spec
#print axioms AlgorithmAnalysis.Change.unordered_exact

#print axioms AlgorithmAnalysis.Forward.closure_exact
#print axioms AlgorithmAnalysis.Forward.closure_spec
#print axioms AlgorithmAnalysis.Forward.tight_iff

#print axioms AlgorithmAnalysis.Horn.least
#print axioms AlgorithmAnalysis.Horn.unsat
#print axioms AlgorithmAnalysis.Horn.solve_cost

#print axioms AlgorithmAnalysis.Fractional.scan_spec
#print axioms AlgorithmAnalysis.Fractional.Certified.optimal
#print axioms AlgorithmAnalysis.Fractional.solve_spec
#print axioms AlgorithmAnalysis.Fractional.bounds_pack

#print axioms AlgorithmAnalysis.Deque.compact_spec
#print axioms AlgorithmAnalysis.Deque.run_spec
#print axioms AlgorithmAnalysis.Deque.slots
#print axioms AlgorithmAnalysis.MonotoneWindow.insert_spec
#print axioms AlgorithmAnalysis.MonotoneWindow.Valid.capacity
#print axioms AlgorithmAnalysis.MonotoneWindow.run_spec
#print axioms AlgorithmAnalysis.MonotoneWindow.agrees
#print axioms AlgorithmAnalysis.MonotoneWindow.scaled
#print axioms AlgorithmAnalysis.MonotoneWindow.bound
#print axioms AlgorithmAnalysis.MonotoneWindow.sharp
#print axioms AlgorithmAnalysis.MonotoneWindow.max_bound
#print axioms AlgorithmAnalysis.MonotoneWindow.max_sharp

namespace Manuscript
open AlgorithmAnalysis.Profile

/-- The same article label can comprise several library results. -/
meta def results : List (String × List Name) := [
  ("lem:prune", [``prune_minimal, ``prune_eq_iff, ``prune_bind, ``score_prune, ``prune_covers]),
  ("thm:contexts", [``contextual_raw]),
  ("thm:exposure", [``adequate_iff, ``exposed_chains]),
  ("thm:width", [``monotone_probes, ``supports_iff, ``chain_cover_iff]),
  ("thm:fixed", [``fixed_probes]),
  ("prop:digits", [``tiered_probes, ``tiers_diminishing, ``chain_price]),
  ("lem:room", [``fee_exposes_iff]),
  ("thm:least", [``rates_expose, ``rates_falling, ``fee_minimum, ``rates_clip]),
  ("thm:magnitude", [``rates_digits_iff, ``fee_gap_eq_iff, ``fee_bits, ``bits_digits]),
  ("thm:prices", [``box_width, ``test_spec, ``diminishing_count, ``test_budget]),
  ("thm:limited", [``limited_iff, ``Adequate.partition]),
  ("thm:extremes", [``limited_width, ``ceiling_iff, ``top_bound]),
  ("thm:tradeoff", [``count_range, ``width_range]),
  ("thm:saturation", [``Saturated.face, ``Saturated.lower, ``Saturated.positional_spec]),
  ("thm:rigidity", [``Saturated.optimal, ``Saturated.inj, ``Saturated.affine]),
  ("thm:linear", [``linear_box, ``linear_point]),
  ("thm:capped", [``cap_point, ``single_adequate, ``targets_card, ``single_count]),
  ("prop:square", [``Square.frontier, ``Square.symmetric_frontier]),
  ("thm:ranked", [``AlgorithmAnalysis.Profile.System.Exact.ranked, ``AlgorithmAnalysis.Profile.System.exact_iff]),
  ("thm:shortRanks", [``AlgorithmAnalysis.Profile.System.exact_bounded_iff]),
  ("thm:search", [``Partition.finite_search, ``AlgorithmAnalysis.Assign.budget_one, ``AlgorithmAnalysis.Assign.budget_bound]),
  ("cor:optimize", [``Partition.ceiling_spec, ``Partition.count_spec]),
  ("lem:horizons", [``Network.through]),
  ("thm:horizons", [``Network.stable_on, ``Network.stable_all, ``Network.stable_one, ``Network.pump_iff]),
  ("prop:karatsuba-pair", [``AlgorithmAnalysis.Karatsuba.correct, ``AlgorithmAnalysis.Karatsuba.count]),
  ("prop:kd-all", [``AlgorithmAnalysis.KDTree.worst]),
  ("prop:median-groups", [``AlgorithmAnalysis.Five.terminate, ``AlgorithmAnalysis.Five.verified]),
  ("prop:knuth-trials", [``AlgorithmAnalysis.Knuth.optimal, ``AlgorithmAnalysis.Knuth.quadratic]),
  ("prop:lcs-split", [``AlgorithmAnalysis.Hirschberg.reconstruct]),
  ("prop:incremental-tests", [``AlgorithmAnalysis.Incremental.expected]),
  ("prop:pairing-links", [``AlgorithmAnalysis.Pairing.amortized])
]

/-- Follow proof references through local helpers to the next cited result. -/
meta def references (env : Environment) (localNames stops : NameSet) (root : Name) : List Name :=
  Id.run do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut found := []
    while !todo.isEmpty do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if n != root && stops.contains n then
        found := n :: found
      else if let some info := env.find? n then
        let some body := info.value? (allowOpaque := true) | continue
        for c in body.getUsedConstants do
          if localNames.contains c then todo := c :: todo
    return found

run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AlgorithmAnalysis).isPrefixOf mod then
      for n in data.constNames do localNames := localNames.insert n
  let mut stops : NameSet := {}
  for (_,ns) in results do
    for n in ns do stops := stops.insert n
  let mut rows := ""
  for (label,ns) in results do
    for n in ns do
      let deps := references env localNames stops n
      rows := rows ++ s!"{label}\t{n}\t{label}\t{String.intercalate "," (deps.map toString)}\n"
  IO.FS.writeFile ".lake/route_deps.tsv" rows

end Manuscript
