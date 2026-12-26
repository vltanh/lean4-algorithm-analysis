module
public meta import Lean.Elab.Command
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

#print axioms Prim.prim_optimal
#print axioms Prim.log_budget
#print axioms Repair.sharp
#print axioms Repair.forced
#print axioms Repair.sufficient
#print axioms Nagamochi1992.External.FredmanTarjan1984.heapDeleteMax_spec
#print axioms Nagamochi1992.External.FredmanTarjan1984.heapIncrease_spec
#print axioms Nagamochi1992.runs_unique
#print axioms Charges.transfer
#print axioms Charges.erase
#print axioms Charges.peaks
#print axioms Charges.prim_fine
#print axioms Multi.sharp
#print axioms Engine.generic_time
#print axioms Engine.generic_prim
#print axioms Dual.run
#print axioms Dijkstra.seeded
#print axioms Dijkstra.flat_edge
#print axioms Dijkstra.verified
#print axioms Dijkstra.potential
#print axioms SW.Graph.phase
#print axioms SW.Graph.symmetric_iff
#print axioms SW.verified
#print axioms Charges.client_peaks
#print axioms Charges.generic_fine
#print axioms Charges.sw_fine
#print axioms Charges.dijkstra_fine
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
  ("thm:horizons", [``Network.stable_on, ``Network.stable_all, ``Network.stable_one, ``Network.pump_iff])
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
