# Algorithms by problem

Choose an area and a problem below. Each algorithm name opens its definition. The right column links to the corresponding Lean declarations. Compare [complexity tables](complexity.md) and the [result guide](results.md). The [theorem index](theorems.md) lists the supporting lemmas.

* **Direct** entries concern the specified algorithm, under the stated hypotheses.
* **† Checked** entries give a candidate and a certificate test. A total procedure may fall back to a different solver. A successful check gives no running-time guarantee for the candidate.
* **‡ Upstream** entries link local programs to graph-level proofs in the [pinned development](verification.md). These cut programs use loopless undirected multigraphs on at least two vertices.

A cost is measured in the indicated operations. A proof about the value alone leaves the cost unspecified. In graph problems `n` counts vertices, `m` edges and `M` stored arcs. For a list `n` denotes its length. The prefix `AlgorithmAnalysis.` is omitted from library names where applicable.

## Contents

* **[Graph algorithms](#graph-algorithms)**
  * [Traversal and reachability](#traversal-and-reachability)
  * [Unweighted routes and metrics](#unweighted-routes-and-metrics)
  * [Dependencies and directed cycles](#dependencies-and-directed-cycles)
  * [Components and separators](#components-and-separators)
  * [Vertex peeling](#vertex-peeling)
  * [Functional graphs and rooted trees](#functional-graphs-and-rooted-trees)
  * [Single source and multisource paths](#single-source-and-multisource-paths)
  * [All pairs and reweighting](#all-pairs-and-reweighting)
  * [Bottlenecks and propagation](#bottlenecks-and-propagation)
  * [Spanning trees and forests](#spanning-trees-and-forests)
  * [Global cuts and connectivity](#global-cuts-and-connectivity)
  * [Sparse cut certificates](#sparse-cut-certificates)
  * [Maximum flow and terminal cuts](#maximum-flow-and-terminal-cuts)
  * [Matching and assignment](#matching-and-assignment)
  * [Trails and tours](#trails-and-tours)
  * [Coloring and independent sets](#coloring-and-independent-sets)
  * [Cliques and embeddings](#cliques-and-embeddings)
  * [Implications and satisfiability](#implications-and-satisfiability)
* **[Search and ordering](#search-and-ordering)**
  * [Finding a boundary](#finding-a-boundary)
  * [Batch frequencies](#batch-frequencies)
  * [Sorting by comparison](#sorting-by-comparison)
  * [Sorting by digits](#sorting-by-digits)
  * [Selection and extrema](#selection-and-extrema)
* **[Sequences and strings](#sequences-and-strings)**
  * [Maximum subarray](#maximum-subarray)
  * [Subsequences and alignments](#subsequences-and-alignments)
  * [Pattern matching](#pattern-matching)
  * [Prefix coding](#prefix-coding)
* **[Data structures](#data-structures)**
  * [Queues and counters](#queues-and-counters)
  * [Binary search trees](#binary-search-trees)
  * [Segment trees](#segment-trees)
  * [Priority queues](#priority-queues)
  * [Disjoint sets](#disjoint-sets)
* **[Optimization and constraint solving](#optimization-and-constraint-solving)**
  * [Binomial coefficients](#binomial-coefficients)
  * [Exact change and cutting](#exact-change-and-cutting)
  * [Matrix chains](#matrix-chains)
  * [Packing and partition](#packing-and-partition)
  * [Scheduling intervals](#scheduling-intervals)
  * [Backtracking](#backtracking)
* **[Reusable analysis](#reusable-analysis)**
  * [Recurrences and repeated work](#recurrences-and-repeated-work)
  * [Generic graph scans](#generic-graph-scans)
  * [Joint costs and alternatives](#joint-costs-and-alternatives)
  * [Scalar tests and price optimization](#scalar-tests-and-price-optimization)
  * [Finite transition systems](#finite-transition-systems)
* **[Advanced algorithms](#advanced-algorithms)**
  * [Automata and reductions](#automata-and-reductions)
  * [Decomposition and tables](#decomposition-and-tables)
  * [Amortization and sharing](#amortization-and-sharing)
  * [Finite sample bounds](#finite-sample-bounds)
  * [Search and optimization](#search-and-optimization)
  * [Selection and summaries](#selection-and-summaries)
  * [Parsing and optimization](#parsing-and-optimization)
  * [Storage and matching](#storage-and-matching)
  * [Approximation and verification](#approximation-and-verification)
  * [Terminal separation](#terminal-separation)
  * [Sampling and contraction](#sampling-and-contraction)
  * [Sequence and packing bounds](#sequence-and-packing-bounds)
  * [Automaton simulation](#automaton-simulation)

## Graph algorithms

### Traversal and reachability

[Complexity table](complexity.md#traversal-and-reachability)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Depth-first search (DFS)](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L202)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Reachability from a source list. One stack pop per start and per outgoing entry of a visited vertex. | [`Bucket.verified`](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L192)<br>[`Bounds.stack_exact`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L48) |
| [Breadth-first search (BFS)](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L203)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Multisource hop distances on directed adjacency lists. Unreachable vertices have no finite label. | [`Bucket.verified`](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L192)<br>[`Search.distance_le_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L71)<br>[`Bounds.traverse_reached`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L35)<br>[`Bounds.traverse_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L42) |
| [0–1 BFS](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L37)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Distances for binary lengths. Pops and level changes depend on starts and outgoing entries of reached vertices. | [`Bucket.verified`](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L192)<br>[`Bounds.traverse_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L42)<br>[`Bounds.traverse_reached`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L35) |
| [Indexed reachability](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L47) | Boolean query on caller-defined vertices or a Mathlib simple graph. At most $1+M$ pops. | [`Bounds.Represents.query_spec`](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L50)<br>[`Bounds.simpleGraph_spec`](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L56) |
| [Reachability from an edge list](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L86)<br>[`EdgeList.rows`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L33)<br>[`EdgeList.table`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L27) | Reflexive directed reachability. Preserve parallel arcs and row order. At most $1+m$ stack pops after building the rows. | [`EdgeList.reachable_spec`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L89)<br>[`EdgeList.rows_filter`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L50)<br>[`EdgeList.table_cost`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L35) |
| [Batch reachability](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L96) | Share adjacency lists across $q$ requests. Charge $m$ insertions once and at most $q(1+m)$ pops. | [`EdgeList.batch_spec`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L110)<br>[`EdgeList.batch_exact`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L101) |
| [Transitive closure](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)<br>[`Search.traversals`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L21) | All reflexive reachability pairs by repeated DFS. Sharp bound of $n(1+M)$ pops. | [`Search.closure_iff`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L25)<br>[`Search.closure_work_eq_iff`](../AlgorithmAnalysis/Graphs/Traversal/Coverage.lean#L91)<br>[`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30) |

### Unweighted routes and metrics

[Complexity table](complexity.md#unweighted-routes-and-metrics)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Shortest path by reverse BFS](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L42) | Returns a simple shortest route, lexicographically least for sorted rows. Counts queue work and forward inspections separately. | [`Routes.shortest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L193)<br>[`Routes.shortest_least`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L262)<br>[`Routes.shortest_inspections`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L458) |
| [Shortest path membership](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L346)<br>[`Routes.measuredThrough`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L482) | Use forward and reverse distances to identify all vertices lying on some shortest route. | [`Routes.through_iff`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L360)<br>[`Routes.midpoint`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L407)<br>[`Routes.measuredThrough_spec`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L486) |
| [Eccentricity](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L113)<br>[`Search.eccentricities`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L191) | Maximum directed distance from a vertex, finite exactly when every destination is reachable. | [`Search.eccentricity_le_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L126)<br>[`Search.eccentricity_finite_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L139)<br>[`Search.eccentricities_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L194)<br>[`Search.distanceRow_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L185) |
| [Radius](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L117)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Least eccentricity, with infinity for an absent finite center. | [`Search.radius_le_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L134)<br>[`Search.radius_finite_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L150)<br>[`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |
| [Diameter](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L116)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Greatest directed distance. The twice-radius bound assumes symmetric adjacency. | [`Search.diameter_finite_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L144)<br>[`Search.diameter_le_twice_radius`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L168)<br>[`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |
| [Center](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L121)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Vertices attaining the minimum eccentricity. | [`Search.center_iff`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L154)<br>[`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |

### Dependencies and directed cycles

[Complexity table](complexity.md#dependencies-and-directed-cycles)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Cycle detection by reachability](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L18)<br>[`Search.measuredCycle`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L25) | Look for an arc whose head reaches its tail. Self-loops count. | [`Search.cycle_iff`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L21)<br>[`Search.measuredCycle_spec`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L29) |
| [Kahn topological sort](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82)<br>[`Search.Kahn.measured`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L55) | Orders a DAG. The residual set is precisely the vertices downstream of directed cycles. | [`Search.kahn_iff`](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L134)<br>[`Search.kahn_blocked`](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L98)<br>[`Search.Kahn.measured_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L58)<br>[`Search.Kahn.measured_sharp`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L92) |
| [DFS topological sort](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L37) | Reverse finish order is topological exactly on DAGs. The forest uses $2n+M$ stack requests. | [`Postorder.topo_iff`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L449)<br>[`Postorder.forest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L433)<br>Checked variant† [`Search.topological`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L68) → [`Total.topo`](../AlgorithmAnalysis/Graphs/Checked.lean#L84) |
| [Transitive reduction](../AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L20)<br>[`Search.closure`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22) | The DAG reduction preserves reachability and every retained arc is necessary. | [`Search.reduction_path_iff`](../AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L67)<br>[`Search.reduction_minimal`](../AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L48)<br>[`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30) |

### Components and separators

[Complexity table](complexity.md#components-and-separators)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Connected components](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L34) | Root tags characterize components on symmetric rows. A full forest charges $2n+M$ requests. | [`Postorder.components_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L529)<br>[`Postorder.forest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L433)<br>Checked variant† [`Search.components`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L67) → [`Total.components`](../AlgorithmAnalysis/Graphs/Checked.lean#L172) |
| [Kosaraju SCC](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469) | Two DFS passes identify mutual reachability. Transpose construction is excluded from the stack count. | [`Postorder.kosaraju_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L506)<br>Checked variant† [`Search.kosaraju`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L69) → [`Total.kosaraju`](../AlgorithmAnalysis/Graphs/Checked.lean#L171) |
| [Tarjan SCC](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L79)†<br>[`Search.checkedSCC`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L111) | The checker compares label equality with mutual reachability. It can return the reference relation. | [`Search.scc_verified`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L115)<br>Checked by [`Total.tarjan`](../AlgorithmAnalysis/Graphs/Checked.lean#L170) |
| [Component ranks](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L19) | Component order from finishing times and a search on the transpose. | [`Postorder.ranks_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L47) |
| [Predecessor set ranks](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L64)<br>[`Search.closure`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)<br>[`Search.sorted`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L100) | An all-sources reachability construction gives equal keys exactly on the same strongly connected component. | [`Search.number_iff`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L84)<br>[`Search.number_mono`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L78)<br>[`Search.sorted_iff`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L104)<br>[`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30) |
| [Bridges and articulation points by deletion](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L32)<br>[`Lowlink.byDeletion`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L51) | Tests reachability after vertex or edge deletion. Parallel edges have different identifiers. | [`Lowlink.correct`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L44)<br>[`Lowlink.byDeletion_exact`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L61) |
| [Lowlink bridges, cut vertices and blocks](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L77)† | The lowlink output is compared to the deletion characterization of the returned relations. | [`Lowlink.correct`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L44)<br>Checked by [`Lowlink.solve`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L133) |

### Vertex peeling

[Complexity table](complexity.md#vertex-peeling)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [k-core](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L64)<br>[`Search.Core.measured`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L129) | Greatest induced set with the required minimum outdegree. Counts distinct nonself neighbors. | [`Search.kCore_spec`](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L66)<br>[`Search.kCore_iff`](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L71)<br>[`Search.Core.measured_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L131) |
| [Core numbers](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L79)<br>[`Search.Core.numbers`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L137) | The largest core threshold containing each vertex. | [`Search.coreNumber_iff`](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L83)<br>[`Search.Core.numbers_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L141) |
| [Degeneracy](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L103)<br>[`Search.Core.numbers`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L137) | Maximum core number, characterized by the degree condition on every induced subgraph. | [`Search.degeneracy_le_iff`](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L107)<br>[`Search.Core.degeneracy_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L150) |

### Functional graphs and rooted trees

[Complexity table](complexity.md#functional-graphs-and-rooted-trees)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Floyd cycle finding](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L232) | Find the entry, stem and period under repeated application of a function. Sharp bounds count function calls. | [`Cycle.floyd_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L253)<br>[`Cycle.detect_cost_bound`](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L212)<br>[`Cycle.floyd_sharp`](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L313) |
| [Binary lifting](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L22) | Store iterates at powers of two. A table with $h$ levels costs $nh$ cells. | [`Lifting.build_spec`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L66) |
| [Ancestor queries](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L27) | Jump $d$ steps for $d<2^h$ in exactly $h$ bit tests. Larger indices are reduced modulo $2^h$. | [`Lifting.jump_spec`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L85)<br>[`Lifting.jump_mod`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L107) |
| [Lowest common ancestor (LCA)](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L48) | Given the rooted depth invariant and enough levels, alignment and simultaneous lifting use at most $3h+1$ tests. | [`Lifting.lca_exact`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L228)<br>[`Lifting.lca_spec`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L270) |

### Single source and multisource paths

[Complexity table](complexity.md#single-source-and-multisource-paths)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Dijkstra with a hollow heap](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19) | Nonnegative real arcs, a source mask and tight parents. Includes flat input loading in the RAM step bound. | [`Dijkstra.verified`](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L106) |
| [Dijkstra with seed costs](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Dual.lean#L11) | Start at any finite seed price on represented arc lists. Feasible reweighting interprets signed distances. | [`Dijkstra.seeded`](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Distances.lean#L165)<br>[`Dijkstra.potential`](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Potential.lean#L44) |
| [Dijkstra with a target](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25) | Use a zero heuristic on nonnegative integer weights. Stop when the target is selected. | [`Setting.dijkstra_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L94)<br>[`Setting.goal_spec`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L251) |
| [A* search](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25) | A consistent integer heuristic permits early stopping. Counts minimum comparisons and relaxation attempts. | [`Setting.astar_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L76)<br>[`Setting.astar_eq_floyd`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L104) |
| [Bellman–Ford](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110)<br>[`Bounds.signed`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L121)<br>[`Closure.signedRow`](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean#L356)<br>[`Total.bellmanFord`](../AlgorithmAnalysis/Graphs/Checked.lean#L166) | In-place passes followed by reachability from changed vertices. Classifies each destination separately. | [`Closure.bellmanFord_exact`](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean#L295)<br>[`Closure.bellmanFord_neg_iff`](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean#L311)<br>[`Bounds.signed_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L124) |
| [Priced Bellman–Ford](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L81) | Independent prices for relaxation attempts and stack pops. Includes downstream propagation. | [`Bounds.pricedSigned_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L99)<br>[`Bounds.pricedSigned_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L113) |
| [DAG shortest paths](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L73)<br>[`Bounds.pass`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L18) | One pass through vertices in topological order on signed DAGs. The pass counts present arcs. | [`Closure.dagShortest_exact`](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L77)<br>[`Bounds.dag_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L48)<br>Checked variant† [`Closure.dag`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L97) → [`Total.dag`](../AlgorithmAnalysis/Graphs/Checked.lean#L168) |
| [DAG longest paths](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L118)<br>[`Bounds.longestPass`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L56) | Negate integer weights and solve in topological order. Requires acyclicity. | [`Closure.dagLongest_spec`](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L120)<br>[`Bounds.longestPass_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L62) |
| [Checking a shortest-path row](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L25)<br>[`Bounds.checkRow`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L30)<br>[`Closure.certify`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L87) | A zero source, tight paths to finite vertices and outgoing inequalities certify a row. The total wrapper can use signed closure on failure. | [`Closure.sound`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L36)<br>[`Bounds.checkRow_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L37) |

### All pairs and reweighting

[Complexity table](complexity.md#all-pairs-and-reweighting)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Floyd–Warshall closure](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L83)<br>[`Closure.measuredFloyd`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L206) | Classifies every pair as unreachable, finite or unbounded below. Arbitrary signed integer entries. | [`Closure.verified`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L179)<br>[`Closure.bellmanFord_eq_floyd`](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean#L380)<br>[`Closure.measuredFloyd_exact`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L210) |
| [Floyd matrix machine](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112) | Tagged signed closure on alternating pages. Exactly $11n^3+10n^2+9n+4$ instructions. | [`MatrixRAM.verified`](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L156) |
| [Johnson potentials](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L118)<br>[`AllPairs.prepare`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L26) | A feasible potential exists exactly in the absence of negative closed walks. | [`Closure.potential_minimum`](../AlgorithmAnalysis/Graphs/Paths/Johnson.lean#L121)<br>[`Closure.potential_feasible_iff`](../AlgorithmAnalysis/Graphs/Paths/Johnson.lean#L148)<br>[`Closure.exists_feasible_iff`](../AlgorithmAnalysis/Graphs/Paths/Johnson.lean#L160)<br>[`AllPairs.prepare_exact`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L47)<br>[`AllPairs.check_exact`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L69) |
| [Johnson all-pairs paths](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L41) | Returns the matrix or rejects a negative cycle. Counts relaxation attempts, feasibility visits and the comparisons and relaxations in all searches. | [`AllPairs.johnson_spec`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L115)<br>[`AllPairs.johnson_exact`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L103) |
| [Johnson with ordered sets](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L150)†<br>[`Closure.apsp`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L152) | Check rows of a reweighted ordered-set search. The fallback uses Floyd–Warshall and covers reachable negative cycles. | [`Closure.sound`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L36)<br>[`Closure.verified`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L179)<br>Checked by [`Total.johnson`](../AlgorithmAnalysis/Graphs/Checked.lean#L169) |

### Bottlenecks and propagation

[Complexity table](complexity.md#bottlenecks-and-propagation)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Widest paths](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L41)<br>[`Bottleneck.measuredWidest`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L144) | Maximize the least edge value. A separating cut certifies a finite optimum. | [`Bottleneck.widest_iff`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L82)<br>[`Bottleneck.separating_cut`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L114)<br>[`Bottleneck.measuredWidest_spec`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L149) |
| [Minimax paths](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L46)<br>[`Bottleneck.measuredMinimax`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L163) | Minimize the greatest edge value by threshold reachability. | [`Bottleneck.minimax_iff`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L101)<br>[`Bottleneck.measuredMinimax_spec`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L168) |
| [Minimax label setting](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L127) | Use a maximum along each path and minimum over paths. Costs are selection comparisons and relaxations. | [`Setting.bottleneck_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L161)<br>[`Setting.bottleneck_minimax_iff`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L169) |
| [Maximum seed propagation](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18) | The source-key rule finds the greatest seed reaching each vertex in the shared RAM scan. | [`Propagation.verified`](../AlgorithmAnalysis/Graphs/Paths/Propagation.lean#L84)<br>[`Propagation.reachable`](../AlgorithmAnalysis/Graphs/Paths/Propagation.lean#L88) |

### Spanning trees and forests

[Complexity table](complexity.md#spanning-trees-and-forests)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Prim](../AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18) | Maximum forest on symmetric real-weight lists with a common sentinel below every weight. Preserves threshold connectivity and optimizes monotone transformed totals. | [`Prim.prim_runs`](../AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L215)<br>[`Prim.prim_optimal`](../AlgorithmAnalysis/Graphs/Forests/Prim/Optimal.lean#L186) |
| [Kruskal](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L130)<br>[`Forest.measuredKruskal`](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L204) | Minimum spanning forest with integer weights, characterized at all weight thresholds. | [`Forest.minimum`](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L137)<br>[`Forest.optimal`](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L47)<br>[`Forest.measuredKruskal_exact`](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L206) |
| [Kruskal with union by size](../AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28) | Mergesort and disjoint sets reproduce the edge identities, including ties. Counts key comparisons and parent reads. | [`SortedForest.kruskal_spec`](../AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L84)<br>[`Disjoint.kruskal_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L387) |
| [Borůvka](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L71)† | The wrapper checks spanning and comparison to the Kruskal cost. On failure it returns the reference solution. | [`Forest.optimal`](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L47)<br>Checked by [`Forest.solve`](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L93) |

### Global cuts and connectivity

[Complexity table](complexity.md#global-cuts-and-connectivity)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Stoer–Wagner](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13) | Minimum cut in original vertex names for nonnegative symmetric real capacities and at least two vertices. | [`SW.verified`](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L92)<br>[`FlatArcs.Graph.symmetric_iff`](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Capacities.lean#L137) |
| [CAPFOREST](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L365)‡ | Maximum-adjacency ordering and edge labels for a capacitated multigraph. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L155) |
| [Nagamochi–Ibaraki min cut](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L369)‡ | Loopless multigraph with positive real capacities. Returns the minimum value and marks crossing edge identities. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L293) |
| [Edge connectivity by contraction](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L334)‡ | Return the edge connectivity and mark a minimum cut in $O(1+mn)$ RAM steps. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L38) |
| [Edge connectivity by doubling](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L354)‡ | Use sparse prefixes to return the value and a minimum cut in $O(1+m+\lambda n^2)$ steps. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Doubling.lean#L146) |
| [Hybrid edge connectivity](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L382)‡ | A minimum cardinality edge cut in an unweighted multigraph. Combines doubling and the unit-capacity solver. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Fast.lean#L146) |
| [Threshold connectivity](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L347)‡ | Tests edge connectivity against a positive threshold. Returns a minimum cut at or below the threshold. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Doubling.lean#L34) |

### Sparse cut certificates

[Complexity table](complexity.md#sparse-cut-certificates)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Sparse subgraph construction](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L338)‡ | Select forest layers for the supplied threshold. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L133) |
| [Simple graph prefix repair](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L22) | Restore the next layer in maximum-adjacency order. Sharp worst repair cost and separate bounds for tie choices. | [`Repair.upper`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L195)<br>[`Repair.sharp`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L309)<br>[`Repair.Split.scarce_sharp`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Ties.lean#L350) |
| [Multigraph prefix repair](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L21) | Preserve edge identities across small cuts. Sharp bounds count restored parallel edges separately. | [`Multi.upper`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L100)<br>[`Multi.sharp`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L195) |

### Maximum flow and terminal cuts

[Complexity table](complexity.md#maximum-flow-and-terminal-cuts)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Edmonds–Karp](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122) | Maximum flow and equal cut for nonnegative integer capacities and distinct terminals. Bounds successful augmentations. | [`Flow.edmonds_karp`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L124)<br>[`Flow.increase`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L30)<br>[`Flow.budget_le`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L120) |
| [Layered shortest augmentation](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L129)† | Proposes a flow and side. The separate shortest-flow solver handles unsuccessful checks. | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83)<br>Checked by [`Flow.maxFlow`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L138) |
| [Dinic](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L130)† | Layered blocking-flow candidate. Certify conservation, capacity and equality with the cut value. | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83)<br>Checked by [`Flow.maxFlow`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L138) |
| [Push–relabel](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L133)† | Preflow candidate. The same flow and cut checker certifies accepted answers. | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83)<br>Checked by [`Flow.maxFlow`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L138) |
| [Gomory–Hu pair queries](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L21)†<br>[`Flow.query`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L84)<br>[`Flow.certified`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L95) | Given a tree and certified bonds, a separating side and a chain certify a single pair cut. The fallback solves that pair directly. | [`Flow.chain_bound`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L62)<br>Checked by [`Total.pairCut`](../AlgorithmAnalysis/Graphs/Checked.lean#L176) |

### Matching and assignment

[Complexity table](complexity.md#matching-and-assignment)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Greedy maximal matching](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L29)<br>[`Matching.measuredGreedy`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L137) | Maximal matching and a factor-two bound on maximum cardinality. | [`Matching.greedy_spec`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L102)<br>[`Matching.measuredGreedy_exact`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L141) |
| [Endpoint vertex cover](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L33)<br>[`Matching.measuredGreedy`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L137) | The endpoints of the greedy matching cover all nonloop edges within twice the optimum. | [`Matching.greedy_spec`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L102)<br>[`Matching.Cover.bound`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L93)<br>[`Matching.measuredGreedy_exact`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L141) |
| [Bipartite matching and minimum cover](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L59) | Integral flow yields a maximum matching and minimum cover of equal size. Each augmentation adds one matched pair. | [`Bipartite.solve_spec`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L235)<br>[`Bipartite.solve_exact`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L321) |
| [Hall assignment](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L459)<br>[`Bipartite.assignment`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L427) | Find an injection on permitted pairs or a deficient left set. The cut attains maximum deficiency. | [`Bipartite.assignment_spec`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L433)<br>[`Bipartite.hall_witness`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L399)<br>[`Bipartite.hall_deficiency`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L367)<br>[`Bipartite.hall_iff`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L405)<br>[`Bipartite.solve_exact`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L321) |
| [Hopcroft–Karp](../AlgorithmAnalysis/Graphs/Matching/Augment.lean#L110)† | For a supplied bipartition, test the matching against a vertex cover. A total fallback can enumerate edge subsets. | [`Matching.verified`](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean#L83)<br>Checked by [`Total.hopcroftKarp`](../AlgorithmAnalysis/Graphs/Checked.lean#L163) |
| [Edmonds blossom](../AlgorithmAnalysis/Graphs/Matching/Augment.lean#L82)† | Check a matching against vertex and odd-set charges. The sets may overlap. | [`Matching.verified`](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean#L83)<br>[`Matching.duality`](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean#L57)<br>Checked by [`Total.blossom`](../AlgorithmAnalysis/Graphs/Checked.lean#L162) |
| [Hungarian assignment](../AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L44)† | Signed square cost matrix. Verify a permutation with tight feasible potentials or search all maps. | [`Assignment.verified`](../AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L35)<br>Checked by [`Total.assignment`](../AlgorithmAnalysis/Graphs/Checked.lean#L125) |

### Trails and tours

[Complexity table](complexity.md#trails-and-tours)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Hierholzer Euler trail](../AlgorithmAnalysis/Graphs/Tours/Euler.lean#L32) | Uses each directed arc identity once from a prescribed start. Exactly $2m+1$ outgoing-arc requests on success. Excludes list search and validation. | [`Tours.euler_iff`](../AlgorithmAnalysis/Graphs/Tours/Euler.lean#L277)<br>[`Tours.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Euler.lean#L294)<br>Checked variant† [`Search.hierholzer`](../AlgorithmAnalysis/Graphs/Tours/Check.lean#L20) → [`Total.euler`](../AlgorithmAnalysis/Graphs/Checked.lean#L91) |
| [Hamiltonian path](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22) | With the closure flag off, search permutations after a fixed start. Charges extension and terminal tests. | [`Hamilton.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L53)<br>[`Permute.budget_slack`](../AlgorithmAnalysis/Core/Permute.lean#L213) |
| [Hamiltonian cycle](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22) | With the closure flag on, require the last vertex to connect to the start. The factorial search budget is sharp. | [`Hamilton.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L53)<br>[`Hamilton.sharp`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L74) |

### Coloring and independent sets

[Complexity table](complexity.md#coloring-and-independent-sets)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Bipartite coloring](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L157)<br>[`Search.paint`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L132) | Pair opposite copies of every vertex. Loops prevent two-colorability. Counts stack requests. | [`Postorder.twoColor_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L163)<br>Checked variant† [`Search.bipartite`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L80) → [`Total.color`](../AlgorithmAnalysis/Graphs/Checked.lean#L53) |
| [First-fit coloring](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L49)<br>[`Coloring.measuredFirstFit`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L133) | A proper greedy coloring of the loopless undirected support. Each color is at most the vertex degree, starting from zero. | [`Coloring.firstFit_spec`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L98)<br>[`Coloring.measuredFirstFit_exact`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L135) |
| [Exact k-coloring](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L32) | Color the loopless undirected support within the palette or prove that no such coloring exists. Charges assignment tests. | [`Coloring.color_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L34) |
| [Chromatic number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L52) | Find the least feasible palette for the loopless undirected support by binary search. Counts oracle calls and the work inside them. | [`Coloring.chromatic_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L54) |
| [Maximal independent set](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L51)<br>[`Coloring.measuredFirstFit`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L133) | The zero color class of first-fit is independent and dominates every excluded vertex. | [`Coloring.independent_spec`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L105)<br>[`Coloring.measuredIndependent_exact`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L139) |
| [Independence number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L141) | Maximum size by solving the clique problem in the complement. | [`Clique.independence_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L144)<br>[`Clique.number_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L119) |
| [Minimum vertex cover size](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L142) | Subtract the independence number from the order. Bounds the greedy cover against this optimum. | [`Clique.vertexCover_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L171)<br>[`Clique.greedy_bounds`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L184) |

### Cliques and embeddings

[Complexity table](complexity.md#cliques-and-embeddings)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Clique search](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L78) | Return a clique of a specified size in the loopless undirected support or decide nonexistence. | [`Clique.find_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L80)<br>[`Clique.has_iff`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L93) |
| [Clique number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L117) | Binary search on the first impossible clique size gives the maximum cardinality. | [`Clique.number_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L119) |
| [Subgraph embedding](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205) | Find an injection preserving arcs. The induced mode preserves absent arcs as well, including loops. | [`Embedding.embed_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L208) |
| [Graph isomorphism](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205) | An induced embedding at equal order decides isomorphism of directed graphs. | [`Embedding.isomorphism`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L226) |

### Implications and satisfiability

[Complexity table](complexity.md#implications-and-satisfiability)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [2-SAT](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L105)<br>[`Postorder.model`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L70)<br>[`Search.valuation`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L94) | Paired implication graphs yield a satisfying assignment or a contradiction. Charges DFS stack requests. | [`Postorder.sat_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L108)<br>[`Postorder.model_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L75)<br>[`Search.satisfiable_iff`](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean#L74) |
| [Checking an implication model](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L32)†<br>[`Total.clauses`](../AlgorithmAnalysis/Graphs/Checked.lean#L61) | Test the proposed valuation or certify a contradictory pair by mutual reachability. The total decision covers arbitrary complement maps. | [`Search.conflict`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L22)<br>[`Search.encode_iff`](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean#L85)<br>[`Search.satisfiable_iff`](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean#L74)<br>Checked by [`Total.sat`](../AlgorithmAnalysis/Graphs/Checked.lean#L71) |
| [Implication closure](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L197)<br>[`Search.implication`](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean#L39) | Multisource propagation from assumptions. Counts repeated starts and outgoing entries of reached literals. | [`Postorder.consequences_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L202) |
| [Nearest satisfying model](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L275) | Enforce assumptions on a valid initial model of a paired implication graph. On success the Hamming distance on literals is uniquely minimal. | [`Postorder.extendModel_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L325)<br>[`Postorder.extendModel_nearest`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L349) |

## Search and ordering

### Finding a boundary

[Complexity table](complexity.md#finding-a-boundary)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Linear search](../AlgorithmAnalysis/Core/Threshold.lean#L23) | Find the first true index or the right endpoint. Exact probe count without a monotonicity hypothesis. | [`Boundary.linear_spec`](../AlgorithmAnalysis/Core/Threshold.lean#L48) |
| [Binary search](../AlgorithmAnalysis/Core/Threshold.lean#L37) | First true index for a monotone predicate. Sharp worst probe count, optimal among deterministic binary query trees. | [`Boundary.binary_spec`](../AlgorithmAnalysis/Core/Threshold.lean#L77)<br>[`Boundary.sharp`](../AlgorithmAnalysis/Core/Threshold.lean#L108)<br>[`Boundary.optimal`](../AlgorithmAnalysis/Core/Threshold.lean#L189) |
| [Exponential search](../AlgorithmAnalysis/Sequences/Boundary.lean#L21) | For a monotone predicate double the search range until a known boundary, then bisect the gap. Cost depends on the answer position. | [`Boundary.exponential_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L70) |
| [Lower bound](../AlgorithmAnalysis/Sequences/Boundary.lean#L83) | First key at least the query in a sorted vector. | [`Boundary.lower_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L112) |
| [Upper bound](../AlgorithmAnalysis/Sequences/Boundary.lean#L86) | First key strictly greater than the query in a sorted vector. | [`Boundary.upper_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L120) |
| [Equal range](../AlgorithmAnalysis/Sequences/Boundary.lean#L128) | In a sorted vector recover the whole block of equal keys and its multiplicity using two binary searches. | [`Boundary.locate_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L131)<br>[`Boundary.locate_count`](../AlgorithmAnalysis/Sequences/Boundary.lean#L168) |

### Batch frequencies

[Complexity table](complexity.md#batch-frequencies)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Repeated scans](../AlgorithmAnalysis/Sequences/Frequency.lean#L35)<br>[`Frequency.scan`](../AlgorithmAnalysis/Sequences/Frequency.lean#L20) | Return the multiplicity of every query key in order. Exactly $qn$ equality tests on $n$ entries and $q$ requests. | [`Frequency.scan_exact`](../AlgorithmAnalysis/Sequences/Frequency.lean#L27)<br>[`Frequency.linear_exact`](../AlgorithmAnalysis/Sequences/Frequency.lean#L38) |
| [Sort and search](../AlgorithmAnalysis/Sequences/Frequency.lean#L83)<br>[`Frequency.query`](../AlgorithmAnalysis/Sequences/Frequency.lean#L65) | Sort once and compute both range endpoints for each request. At most $nd+1-2^d+2q\lceil\log_2(n+1)\rceil$ comparisons for $d=\lceil\log_2(\max(1,n))\rceil$. | [`Frequency.indexed_spec`](../AlgorithmAnalysis/Sequences/Frequency.lean#L88)<br>[`Frequency.query_spec`](../AlgorithmAnalysis/Sequences/Frequency.lean#L70) |
| [Choosing a frequency strategy](../AlgorithmAnalysis/Sequences/Frequency.lean#L108) | Use the smaller comparison budget. A strict advantage over scanning follows when the sort and search bound is below $qn$. | [`Frequency.adaptive_spec`](../AlgorithmAnalysis/Sequences/Frequency.lean#L112)<br>[`Frequency.cheaper_index`](../AlgorithmAnalysis/Sequences/Frequency.lean#L100) |

### Sorting by comparison

[Complexity table](complexity.md#sorting-by-comparison)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Insertion sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L27) | Comparison count lies between the inversion count and that count plus at most $n-1$ for nonempty inputs. | [`Ordering.insertion_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L117)<br>[`Ordering.insertion_adaptive`](../AlgorithmAnalysis/Sequences/Ordering.lean#L255)<br>[`Ordering.insertion_decreasing`](../AlgorithmAnalysis/Sequences/Ordering.lean#L283) |
| [Selection sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L502) | Extract a minimum on each pass. Exactly $n(n-1)/2$ comparisons in total. | [`Ordering.selectionSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L505)<br>[`Ordering.passes_agree`](../AlgorithmAnalysis/Sequences/Ordering.lean#L513) |
| [Bubble sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L503) | Right-to-left adjacent comparisons. The same exact cost as selection sort. | [`Ordering.bubbleSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L509)<br>[`Ordering.passes_agree`](../AlgorithmAnalysis/Sequences/Ordering.lean#L513) |
| [Mergesort](../AlgorithmAnalysis/Sequences/Ordering.lean#L43)<br>[`Ordering.merge`](../AlgorithmAnalysis/Sequences/Ordering.lean#L31) | Balanced halves and ordered merge. At most $nd+1-2^d$ comparisons for ceiling log $d$, with $d=0$ on empty input. | [`Ordering.mergeSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L179)<br>[`Ordering.mergeSort_comparisons`](../AlgorithmAnalysis/Sequences/Ordering.lean#L378) |
| [Quicksort](../AlgorithmAnalysis/Sequences/Ordering.lean#L78)<br>[`Ordering.partition`](../AlgorithmAnalysis/Sequences/Ordering.lean#L45) | First pivot, sending ties right. Nondecreasing lists attain the quadratic comparison bound. | [`Ordering.quickSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L201)<br>[`Ordering.quickSort_increasing`](../AlgorithmAnalysis/Sequences/Ordering.lean#L305) |
| [Leftist heapsort](../AlgorithmAnalysis/Sequences/HeapSort.lean#L13)<br>[`Leftist.Heap.load`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L57)<br>[`Leftist.Heap.drain`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L59) | Build a meldable heap, then drain it in order. At most $3n\lfloor\log_2(n+1)\rfloor$ key comparisons. | [`Leftist.Heap.sort_bound`](../AlgorithmAnalysis/Sequences/HeapSort.lean#L15)<br>[`Leftist.Heap.sort_eq_mergeSort`](../AlgorithmAnalysis/Sequences/HeapSort.lean#L37) |

### Sorting by digits

[Complexity table](complexity.md#sorting-by-digits)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Stable bucket distribution](../AlgorithmAnalysis/Sequences/Radix.lean#L28) | Preserves record order inside each finite bucket. Counts record insertions and bucket visits. | [`Radix.distribute_spec`](../AlgorithmAnalysis/Sequences/Radix.lean#L112) |
| [LSD radix sort](../AlgorithmAnalysis/Sequences/Radix.lean#L244) | Stable by processed low digits. Each pass costs $n+r$ insertions and bucket visits in radix $r$. | [`Radix.pass_spec`](../AlgorithmAnalysis/Sequences/Radix.lean#L249)<br>[`Radix.sort_spec`](../AlgorithmAnalysis/Sequences/Radix.lean#L266)<br>[`Radix.Stable.eq_mergeSort`](../AlgorithmAnalysis/Sequences/Radix.lean#L156) |

### Selection and extrema

[Complexity table](complexity.md#selection-and-extrema)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Quickselect](../AlgorithmAnalysis/Sequences/Selection.lean#L29) | Zero-based rank with duplicate keys and out-of-range failure. Exact comparison count on sorted input. | [`Ordering.selectK_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L42)<br>[`Ordering.selectK_rank`](../AlgorithmAnalysis/Sequences/Selection.lean#L135)<br>[`Ordering.selectK_sorted_cost`](../AlgorithmAnalysis/Sequences/Selection.lean#L82) |
| [Median](../AlgorithmAnalysis/Sequences/Selection.lean#L31) | Select index $n/2$ rounded down, the upper median of a nonempty list. | [`Ordering.median_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L142)<br>[`Ordering.selectK_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L42) |
| [Pairwise minimum and maximum](../AlgorithmAnalysis/Sequences/Selection.lean#L158) | Both extremes in one paired scan with an exact comparison count, including the empty case. | [`Ordering.extrema_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L204)<br>[`Ordering.extrema_select`](../AlgorithmAnalysis/Sequences/Selection.lean#L225) |

## Sequences and strings

### Maximum subarray

[Complexity table](complexity.md#maximum-subarray)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Kadane with an empty segment](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L66)<br>[`MaxSegment.scan`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L58) | Maximum sum of a contiguous segment, allowing the empty one. Exactly $2n$ comparisons. | [`MaxSegment.kadane_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L81)<br>[`MaxSegment.scan_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L68) |
| [Kadane with a required entry](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L139) | Return no answer on empty input and the best nonempty segment sum otherwise. Exactly $2\max(0,n-1)$ comparisons. | [`MaxSegment.nonempty_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L143)<br>[`MaxSegment.conventions`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L152) |
| [Dynamic maximum subarray](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L252)<br>[`MaxSegment.build`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L248)<br>[`MaxSegment.replace`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L255)<br>[`MaxSegment.Block.join`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L185) | Answer arbitrary half-open intervals under point updates. Each answer equals a fresh scan allowing an empty segment. One comparison per item encoding and four per tree join. | [`MaxSegment.Block.agrees`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L227)<br>[`MaxSegment.build_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L264)<br>[`MaxSegment.query_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L270)<br>[`MaxSegment.replace_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L279) |

### Subsequences and alignments

[Complexity table](complexity.md#subsequences-and-alignments)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Longest increasing subsequence length](../AlgorithmAnalysis/Sequences/Subsequence.lean#L33) | Maintain least possible tails by binary search. Tight lower and upper probe counts for fixed input and output lengths. | [`Subsequence.lis_spec`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L255)<br>[`Subsequence.lis_fixed`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L424)<br>[`Subsequence.repeat_first`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L461)<br>[`Subsequence.repeat_last`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L503) |
| [Longest common subsequence (LCS)](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L97) | Return a longest common subsequence. One interior cell per pair of positions. | [`Grid.lcs_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L111) |
| [Shortest common supersequence (SCS)](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L303) | Return a shortest supersequence. Its length plus the LCS length equals the sum of input lengths. | [`Grid.scs_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L374)<br>[`Grid.scs_lcs`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L385) |
| [Levenshtein edit distance](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L155) | Minimum unit-cost alignment by the Wagner–Fischer recurrence. Metric laws and bounds via the LCS length. | [`Grid.edit_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L190)<br>[`Grid.edit_triangle`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L296)<br>[`Grid.edit_lcs`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L438) |

### Pattern matching

[Complexity table](complexity.md#pattern-matching)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Failure table construction](../AlgorithmAnalysis/Sequences/Pattern.lean#L50) | The longest proper border for every nonempty prefix. Sharp character-comparison bound. | [`Pattern.build_bound`](../AlgorithmAnalysis/Sequences/Pattern.lean#L240)<br>[`Pattern.build_sharp`](../AlgorithmAnalysis/Sequences/Pattern.lean#L433) |
| [Knuth–Morris–Pratt (KMP)](../AlgorithmAnalysis/Sequences/Pattern.lean#L59) | All occurrence endpoints including overlaps. Sharp joint preprocessing and scan bound for each length pair over alphabets of size at least three. | [`Pattern.kmp_iff`](../AlgorithmAnalysis/Sequences/Pattern.lean#L353)<br>[`Pattern.kmp_worst_le`](../AlgorithmAnalysis/Sequences/Pattern.lean#L566)<br>[`Pattern.kmp_worst_attained`](../AlgorithmAnalysis/Sequences/Pattern.lean#L574) |

### Prefix coding

[Complexity table](complexity.md#prefix-coding)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Huffman by linear selection](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L98) | Minimum weighted binary prefix length. Exactly $(n-1)^2$ weight comparisons on nonempty input. | [`Huffman.huffman_spec`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L447)<br>[`Huffman.huffman_prefix_optimal`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L589) |
| [Huffman with two queues](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L41) | Start with sorted weights. Sharp maximum of $\max(0,2n-5)$ queue-front comparisons. | [`Huffman.TwoQueue.sorted_best`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L332)<br>[`Huffman.TwoQueue.sorted_sharp`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L143)<br>[`Huffman.TwoQueue.sorted_bound`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L99) |
| [Huffman with presorting](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L378) | Sort by weight and label before merging. Same optimal objective as linear selection. | [`Huffman.TwoQueue.encode_bound`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L406)<br>[`Huffman.TwoQueue.agrees`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L428) |
| [Prefix code decoding](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L42)<br>[`Huffman.measuredDecode`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L53) | Accept exactly the complete leaf paths for a single codeword. | [`Huffman.decode_iff`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L181)<br>[`Huffman.paths_spec`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L156)<br>[`Huffman.measuredDecode_spec`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L61) |

## Data structures

### Queues and counters

[Complexity table](complexity.md#queues-and-counters)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [FIFO queue from two stacks](../AlgorithmAnalysis/DataStructures/Queue.lean#L45)<br>[`Queue.step`](../AlgorithmAnalysis/DataStructures/Queue.lean#L33) | Sequence of pushes and pops, including empty pops. Sharp request and transfer count. | [`Queue.run_spec`](../AlgorithmAnalysis/DataStructures/Queue.lean#L92)<br>[`Queue.run_bound`](../AlgorithmAnalysis/DataStructures/Queue.lean#L84)<br>[`Queue.worst_iff`](../AlgorithmAnalysis/DataStructures/Queue.lean#L143) |
| [Binary counter](../AlgorithmAnalysis/DataStructures/Queue.lean#L186)<br>[`BinaryCounter.increment`](../AlgorithmAnalysis/DataStructures/Queue.lean#L180) | A popcount potential accounts for every bit flip. The upper bound from zero is attained at powers of two. | [`BinaryCounter.run_spec`](../AlgorithmAnalysis/DataStructures/Queue.lean#L210)<br>[`BinaryCounter.from_zero_sharp`](../AlgorithmAnalysis/DataStructures/Queue.lean#L269) |

### Binary search trees

[Complexity table](complexity.md#binary-search-trees)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Lookup](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L102) | Membership in a valid tree. The height is the exact worst successful visit count for a nonempty tree. | [`SearchTree.search_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L154)<br>[`SearchTree.search_height`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L297) |
| [Insertion](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L108) | Insert a missing key or retain the tree on a duplicate. At most one path of visits. | [`SearchTree.put_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L174)<br>[`SearchTree.put_duplicate`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L288) |
| [Deletion](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L116)<br>[`SearchTree.popMin`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L35) | Remove a key if present, including successor extraction within the height bound. | [`SearchTree.erase_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L250)<br>[`SearchTree.erase_absent`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L292) |
| [Median rebuilding](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L42) | Minimum height with the same inorder sequence. Exactly $n$ constructed nodes. | [`SearchTree.balance_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L77)<br>[`SearchTree.height_lower`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L65)<br>[`SearchTree.rebalance`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L259) |

### Segment trees

[Complexity table](complexity.md#segment-trees)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Range products on a list](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L30)<br>[`RangeIndex.set`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L38)<br>[`RangeIndex.query`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L35) | Use the least power-of-two capacity. Queries clip to the list and updates outside it do nothing. The charge counts monoid products. | [`RangeIndex.build_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L43)<br>[`RangeIndex.Represents.set_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L66)<br>[`RangeIndex.Represents.query_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L58)<br>[`RangeIndex.read_map`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L88)<br>[`RangeIndex.update_map`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L94) |
| [Segment tree construction](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L41) | Build a perfect tree over an arbitrary monoid using $n-1$ joins for $n$ leaves. | [`SegmentTree.build_spec`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L80) |
| [Point update](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47) | Replace a value and repair stored products. One join per level for an in-range update and none out of range. | [`SegmentTree.set_spec`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L95) |
| [Range query](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | Ordered product of a clipped half-open range. Sharp worst cost of $\max(0,2h-1)$ joins at height $h$. | [`SegmentTree.query_spec`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L206)<br>[`SegmentTree.query_worst`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L272)<br>[`SegmentTree.query_after_set`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L281) |

### Priority queues

[Complexity table](complexity.md#priority-queues)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Leftist heap meld](../AlgorithmAnalysis/DataStructures/Leftist.lean#L46) | The comparison bound is the sum of right ranks minus one, truncated at zero. Interleaving equal-rank heaps attain it. | [`Leftist.Heap.meld_bound`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L128)<br>[`Leftist.Heap.meld_sharp`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L277) |
| [Leftist heap insertion](../AlgorithmAnalysis/DataStructures/Leftist.lean#L55) | Meld a singleton in at most the current rank in key comparisons. | [`Leftist.Heap.insert_spec`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L160)<br>[`Leftist.Heap.rank_bound`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L93) |
| [Leftist heap extract-min](../AlgorithmAnalysis/DataStructures/Leftist.lean#L215) | Remove a minimum and meld the children while preserving the remaining multiset. | [`Leftist.Heap.extractMin_spec`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L219) |
| [Hollow heap insertion](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L38) | Constant amortized RAM budget under the represented heap invariant. | [`RAM.HollowHeap.heapInsert_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L118) |
| [Hollow heap increase-key](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L43) | Amortized RAM bound for raising a key. | [`RAM.HollowHeap.heapIncrease_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L134) |
| [Hollow heap delete-max](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L90) | Return a maximum and consolidate ranks. The RAM bound uses the heap potential. | [`RAM.HollowHeap.heapDeleteMax_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L162) |

### Disjoint sets

[Complexity table](complexity.md#disjoint-sets)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Find](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L33) | Follow parent pointers under the component size invariant. Logarithmic parent reads. | [`Disjoint.Valid.find_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L110)<br>[`Disjoint.Valid.component_bound`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L141) |
| [Union by size](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L38) | Join the smaller component to the larger and report whether they merged. | [`Disjoint.Valid.unite_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L240) |
| [Path compression](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L450) | Same charged reads as finding the root. Subsequent immediate lookup on this path uses at most two reads. | [`Disjoint.compress_reads`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L463)<br>[`Disjoint.Valid.compress_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L502)<br>[`Disjoint.Valid.find_after_compress`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L508) |
| [Incremental connectivity](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L44) | After a list of unions, root equality agrees with connectivity. | [`Disjoint.stream_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L320)<br>[`Disjoint.ClosureOf.connected_iff`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L305) |

## Optimization and constraint solving

### Binomial coefficients

[Complexity table](complexity.md#binomial-coefficients)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Pascal row prefix](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L58)<br>[`Pascal.row`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L25)<br>[`Pascal.advance`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L21) | Fill the first $w$ positive columns of Pascal's triangle in $nw$ additions. For one coefficient use symmetry to take $w=\min(k,n-k)$ when $k\le n$. | [`Pascal.row_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L37)<br>[`Pascal.byRows_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L61) |
| [Pascal dependency rectangle](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L89) | Compute a coefficient in $k(n-k)$ additions for $k\le n$, saving $\min(k,n-k)^2$ additions. Return zero without filling cells if $k>n$. | [`Pascal.grid_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L77)<br>[`Pascal.single_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L94)<br>[`Pascal.savings`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L104) |

### Exact change and cutting

[Complexity table](complexity.md#exact-change-and-cutting)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Minimum cost exact fill](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L115) | Reuse positive-width pieces to fill $n$ exactly at minimum total signed price. For a list of length $m$, try $nm$ entries, including rejected ones. | [`Cutting.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L118)<br>[`Cutting.no_fill_iff`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L134) |
| [Coin change](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L139) | Return a shortest list of positive denominations with the required sum, or certify infeasibility. The charge counts every denomination at each positive target. | [`Cutting.change_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L149) |
| [Rod cutting](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L160) | Maximize signed revenue with no waste. Repeated cuts of a listed length are allowed. Missing lengths can make the problem infeasible. | [`Cutting.rod_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L172)<br>[`Cutting.rod_none`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L184) |

### Matrix chains

[Complexity table](complexity.md#matrix-chains)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Matrix-chain multiplication order](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219)<br>[`MatrixChain.solve`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L190)<br>[`MatrixChain.step`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L84) | Minimize scalar multiplications among order-preserving parenthesizations. Planning a chain of $n$ matrices takes $(n^3-n)/6$ split trials. The empty chain has no plan. | [`MatrixChain.optimize_spec`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L223)<br>[`MatrixChain.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L193)<br>[`MatrixChain.trials_exact`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L179) |

### Packing and partition

[Complexity table](complexity.md#packing-and-partition)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [0/1 knapsack](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43) | Maximum profit and an attaining sublist at capacity $c$. Exactly $n(c+1)$ cells, including zero-weight choices. | [`Packing.pack_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L111)<br>[`Packing.pack_perm`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L136) |
| [Subset sum](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L46) | Construct a sublist with prescribed sum or certify impossibility. | [`Packing.subsetSum_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L143) |
| [Equal partition](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L49) | Reject odd totals without a table and solve subset sum at half the total otherwise. | [`Packing.partition_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L188)<br>[`Packing.partition_cost`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L181) |
| [Two-processor scheduling](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L240) | Split the jobs to minimize both makespan and load difference. | [`Packing.balance_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L245)<br>[`Packing.partition_iff_balance`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L270) |

### Scheduling intervals

[Complexity table](complexity.md#scheduling-intervals)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Earliest finish first](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L25) | Maximum-cardinality compatible sublist in finish order. One test per job. | [`Scheduling.greedy_spec`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L69)<br>[`Scheduling.greedy_positive`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L278) |
| [Weighted interval scheduling](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L151) | Optimal compatible sublist in start order. One reward comparison per job plus binary search probes for compatible successors. | [`Scheduling.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L231)<br>[`Scheduling.solve_positive`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L292)<br>[`Scheduling.solve_sharp`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L357)<br>[`Scheduling.solve_budget`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L326) |

### Backtracking

[Complexity table](complexity.md#backtracking)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Permutation search](../AlgorithmAnalysis/Core/Permute.lean#L109) | Search permutations of the input occurrences without replacement, testing prefixes and leaves. Sharp factorial budget. | [`Permute.Rule.solve_spec`](../AlgorithmAnalysis/Core/Permute.lean#L169)<br>[`Permute.factorial_bound`](../AlgorithmAnalysis/Core/Permute.lean#L225)<br>[`Permute.Rule.sharp`](../AlgorithmAnalysis/Core/Permute.lean#L197)<br>[`Permute.budget_slack`](../AlgorithmAnalysis/Core/Permute.lean#L213) |
| [Finite domain search](../AlgorithmAnalysis/Core/Assign.lean#L69) | Search a list of domains with arbitrary state. Charge extensions and leaf tests. | [`Assign.Rule.run_spec`](../AlgorithmAnalysis/Core/Assign.lean#L99)<br>[`Assign.budget_bound`](../AlgorithmAnalysis/Core/Assign.lean#L49)<br>[`Assign.Rule.limit_bound`](../AlgorithmAnalysis/Core/Assign.lean#L82) |
| [Constraint satisfaction](../AlgorithmAnalysis/Core/Constraints.lean#L58) | A safe test may prune partial assignments. Return a satisfying total map or prove infeasibility. | [`Assign.Problem.solve_spec`](../AlgorithmAnalysis/Core/Constraints.lean#L97)<br>[`Assign.Rule.limit_bound`](../AlgorithmAnalysis/Core/Assign.lean#L82) |
| [Binary constraints](../AlgorithmAnalysis/Core/Constraints.lean#L165) | Test unary domains and pairwise restrictions while assigning finite variables. | [`Assign.Binary.solve_spec`](../AlgorithmAnalysis/Core/Constraints.lean#L167) |
| [N-queens](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L248) | Find a nonattacking placement or certify none exists. Counts attempts and terminal tests. | [`Queens.solve_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L250) |

## Reusable analysis

### Recurrences and repeated work

[Complexity table](complexity.md#recurrences-and-repeated-work)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Measured fold](../AlgorithmAnalysis/Core/Cost.lean#L94) | Accumulate charges in stateful steps. A projection and a potential transfer exact balances or upper bounds. | [`Measured.fold_exact`](../AlgorithmAnalysis/Core/Cost.lean#L146)<br>[`Measured.simulate_exact`](../AlgorithmAnalysis/Core/Ledger.lean#L22)<br>[`Measured.simulate_bound`](../AlgorithmAnalysis/Core/Ledger.lean#L51) |
| [Batch evaluation](../AlgorithmAnalysis/Core/Cost.lean#L118) | Keep results in input order and sum their individual charges. | [`Measured.batch_spec`](../AlgorithmAnalysis/Core/Cost.lean#L129)<br>[`Measured.batch_exact`](../AlgorithmAnalysis/Core/Cost.lean#L122)<br>[`Measured.batch_uniform`](../AlgorithmAnalysis/Core/Choice.lean#L29) |
| [Measured existential test](../AlgorithmAnalysis/Core/Predicates.lean#L15) | Stop on the first passing element. The predicate can have a different budget at each input. | [`Measured.any_spec`](../AlgorithmAnalysis/Core/Predicates.lean#L24) |
| [Measured filtering](../AlgorithmAnalysis/Core/Predicates.lean#L19) | Keep precisely the elements passing the predicate, in order. | [`Measured.filter_spec`](../AlgorithmAnalysis/Core/Predicates.lean#L43)<br>[`Measured.filter_exact`](../AlgorithmAnalysis/Core/Predicates.lean#L35) |
| [Finite set filtering](../AlgorithmAnalysis/Core/Finite.lean#L17) | Keep the elements passing a predicate. Charge each distinct input once. | [`Measured.filterSet_exact`](../AlgorithmAnalysis/Core/Finite.lean#L21)<br>[`Measured.filterSet_uniform`](../AlgorithmAnalysis/Core/Finite.lean#L35) |
| [Table construction](../AlgorithmAnalysis/Core/Tabulate.lean#L61)<br>[`Measured.tabulate`](../AlgorithmAnalysis/Core/Tabulate.lean#L30) | Cache values at finite indices. A callback may itself have a specified cost. | [`Measured.materialize_exact`](../AlgorithmAnalysis/Core/Tabulate.lean#L64)<br>[`Measured.tabulate_exact`](../AlgorithmAnalysis/Core/Tabulate.lean#L49)<br>[`Measured.tabulate_uniform`](../AlgorithmAnalysis/Core/Tabulate.lean#L77) |
| [Rectangular table construction](../AlgorithmAnalysis/Core/Tabulate.lean#L69) | Materialize a function of a row and column as a table of cached rows. | [`Measured.matrix_exact`](../AlgorithmAnalysis/Core/Tabulate.lean#L72) |
| [First match](../AlgorithmAnalysis/Core/Eliminate.lean#L18) | Search a list in order and return the first passing element if one exists. | [`Measured.first_spec`](../AlgorithmAnalysis/Core/Eliminate.lean#L23)<br>[`Measured.first_last`](../AlgorithmAnalysis/Core/Eliminate.lean#L35) |
| [Shrinking passes](../AlgorithmAnalysis/Core/Eliminate.lean#L45) | Stop on a terminal pass or exhausted fuel. Each continuing pass strictly decreases the size. | [`Measured.eliminate_bound`](../AlgorithmAnalysis/Core/Eliminate.lean#L64) |
| [Choosing by cost bound](../AlgorithmAnalysis/Core/Choice.lean#L17) | Execute a branch with the smaller budget. Both branches must satisfy the same result specification in the same cost unit. | [`Measured.cheaper_spec`](../AlgorithmAnalysis/Core/Choice.lean#L20) |
| [Divide and conquer](../AlgorithmAnalysis/Core/Divide.lean#L26) | Ranked recursion with terminal, single-call and split cases. Prove a postcondition and cost recurrence together. | [`Divide.solve_spec`](../AlgorithmAnalysis/Core/Divide.lean#L69)<br>[`Divide.solve_rel`](../AlgorithmAnalysis/Core/Divide.lean#L50) |
| [Layered dynamic programming](../AlgorithmAnalysis/Core/Tabulate.lean#L84) | Fill successive layers from an initial table and a local rule. Combine cell counts with the invariant. | [`Measured.layers_spec`](../AlgorithmAnalysis/Core/Tabulate.lean#L105)<br>[`Measured.layers_cost`](../AlgorithmAnalysis/Core/Tabulate.lean#L98)<br>[`Measured.layers_uniform`](../AlgorithmAnalysis/Core/Tabulate.lean#L118) |
| [Tables with earlier entries](../AlgorithmAnalysis/Core/History.lean#L17) | Read any earlier entries of a growing vector. A local invariant and an additive relation give a whole-table guarantee and a sum of charges. | [`Measured.fill_spec`](../AlgorithmAnalysis/Core/History.lean#L66)<br>[`Measured.fill_exact`](../AlgorithmAnalysis/Core/History.lean#L59)<br>[`Measured.fill_rel`](../AlgorithmAnalysis/Core/History.lean#L44) |
| [Minimum feasible candidate](../AlgorithmAnalysis/Core/Minimize.lean#L25) | Try each alternative once. To prove global optimality it suffices that the candidates are feasible and can match or improve every feasible solution. | [`Minimize.run_spec`](../AlgorithmAnalysis/Core/Minimize.lean#L93)<br>[`Minimize.Optimal.transfer`](../AlgorithmAnalysis/Core/Minimize.lean#L60)<br>[`Minimize.Optimal.le`](../AlgorithmAnalysis/Core/Minimize.lean#L40)<br>[`Minimize.Optimal.none_iff`](../AlgorithmAnalysis/Core/Minimize.lean#L46) |
| [Suffix grid](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L34) | A rectangular recurrence uses the horizontal, vertical and diagonal suffix values. One charge per interior cell. | [`Grid.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L70) |
| [Parametric search](../AlgorithmAnalysis/Core/Parametric.lean#L26) | Optimize via a monotone decision oracle, accounting separately for calls and their internal work. | [`Boundary.priced_spec`](../AlgorithmAnalysis/Core/Parametric.lean#L60)<br>[`Boundary.minimum`](../AlgorithmAnalysis/Core/Parametric.lean#L70) |

### Generic graph scans

[Complexity table](complexity.md#generic-graph-scans)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Worklist expansion](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L37) | Analyze a fixed schedule of possibly repeated requests with a local invariant and explicit costs for requests and entries. | [`Bounds.Expansion.run_spec`](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L42) |
| [Label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L55) | Order-preserving edge actions that never decrease a label. Stop at a selected goal or settle all labels. | [`Setting.goal_spec`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L251)<br>[`Setting.all_spec`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L267)<br>[`Setting.goal_eq_all`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L296) |
| [Priority scan on the real RAM](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18) | Supply a key rule and a client invariant for represented lists. Includes heap and scan work. | [`Engine.greedy_spec`](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L193)<br>[`Engine.generic_time`](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L229) |

### Joint costs and alternatives

[Complexity table](complexity.md#joint-costs-and-alternatives)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Linear repricing](../AlgorithmAnalysis/Core/Joint.lean#L85)<br>[`Profile.price`](../AlgorithmAnalysis/Core/Joint.lean#L20) | Price a vector of event counts. Composition respects addition, and fixed linear prices characterize finite-coordinate growth bounds. | [`Joint.charge_bind`](../AlgorithmAnalysis/Core/Joint.lean#L101)<br>[`Bounds.all_prices`](../AlgorithmAnalysis/Core/Complexity.lean#L93) |
| [RAM instruction prices](../AlgorithmAnalysis/RAM/Charges.lean#L27) | Pay a base instruction cost and a surcharge for each executed event. Transfer and erase costs on the same run. | [`Charges.transfer`](../AlgorithmAnalysis/RAM/Charges.lean#L53)<br>[`Charges.erase`](../AlgorithmAnalysis/RAM/Charges.lean#L84)<br>[`Charges.prim_peak`](../AlgorithmAnalysis/Graphs/Forests/Prim/Charges.lean#L12)<br>[`Charges.cut_peaks`](../AlgorithmAnalysis/Graphs/Cuts/Costs.lean#L15) |
| [Pareto pruning](../AlgorithmAnalysis/Profile/Basic.lean#L74)<br>[`Profile.measuredPrune`](../AlgorithmAnalysis/Profile/Work.lean#L33) | Keep maximal budgets. Every discarded vector has a single witness covering it. | [`Profile.prune_covers`](../AlgorithmAnalysis/Profile/Basic.lean#L85)<br>[`Profile.prune_minimal`](../AlgorithmAnalysis/Profile/Basic.lean#L96)<br>[`Profile.measuredPrune_exact`](../AlgorithmAnalysis/Profile/Work.lean#L35) |
| [Sequential composition](../AlgorithmAnalysis/Profile/Outcomes.lean#L135)<br>[`Profile.measuredSequence`](../AlgorithmAnalysis/Profile/Work.lean#L43) | Respect the result of each alternative when selecting the next computation. Pruning either stage is exact. | [`Profile.sequence_prune`](../AlgorithmAnalysis/Profile/Outcomes.lean#L183)<br>[`Profile.sequence_prune_right`](../AlgorithmAnalysis/Profile/Outcomes.lean#L189)<br>[`Profile.contextual_raw`](../AlgorithmAnalysis/Profile/Outcomes.lean#L320)<br>[`Profile.measuredSequence_exact`](../AlgorithmAnalysis/Profile/Work.lean#L47) |

### Scalar tests and price optimization

[Complexity table](complexity.md#scalar-tests-and-price-optimization)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Symmetric chain decomposition](../AlgorithmAnalysis/Profile/Tests/Box.lean#L163)<br>[`Profile.measuredCode`](../AlgorithmAnalysis/Profile/Work.lean#L93)<br>[`Profile.chainPoint`](../AlgorithmAnalysis/Profile/Tests/Box.lean#L265) | Encode a point of an integer box by its chain and rank. Decode a point at any rank covered by that chain. | [`Profile.chainCode_spec`](../AlgorithmAnalysis/Profile/Tests/Box.lean#L180)<br>[`Profile.chainPoint_inv`](../AlgorithmAnalysis/Profile/Tests/Box.lean#L281)<br>[`Profile.chainPoint_spec`](../AlgorithmAnalysis/Profile/Tests/Box.lean#L299)<br>[`Profile.measuredCode_exact`](../AlgorithmAnalysis/Profile/Work.lean#L95) |
| [Box comparison](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L24) | Test joint coverage with a price per middle-rank point. The left set lies in the box and the axis list covers all active coordinates. | [`Profile.test_spec`](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L111)<br>[`Profile.probe_spec`](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L99)<br>[`Profile.test_budget`](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L169) |
| [Least chain price](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L102)<br>[`Profile.measuredRates`](../AlgorithmAnalysis/Profile/Work.lean#L58)<br>[`Profile.fee`](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L21) | Construct pointwise least normalized prices with diminishing returns that expose a prescribed chain. | [`Profile.fee_minimum`](../AlgorithmAnalysis/Profile/Prices/Minimum.lean#L176)<br>[`Profile.rates_expose`](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L142)<br>[`Profile.rates_falling`](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L122)<br>[`Profile.measuredRates_exact`](../AlgorithmAnalysis/Profile/Work.lean#L61) |
| [Block price compilation](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L178)<br>[`Profile.Blocks.eval`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L38)<br>[`Profile.Blocks.test`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L199) | Compile rank differences into evaluable blocks using a list covering the active axes. Counts entries written and read. | [`Profile.Blocks.compile_cost`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L183)<br>[`Profile.Blocks.response_cost`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L187)<br>[`Profile.Blocks.test_spec`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L216) |
| [Affordable chain partition](../AlgorithmAnalysis/Profile/Optimization/Partition.lean#L157) | Return a feasible partition or prove the test and price limits incompatible. The budget counts search tests. | [`Profile.Partition.solve_spec`](../AlgorithmAnalysis/Profile/Optimization/Partition.lean#L321)<br>[`Profile.Partition.solve_bound`](../AlgorithmAnalysis/Profile/Optimization/SearchBound.lean#L187) |
| [Minimum price ceiling](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L71)<br>[`Profile.Partition.feasible`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L56) | At a fixed test budget find the least feasible integer ceiling, or fail if the width exceeds that budget. | [`Profile.Partition.ceiling_spec`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L81) |
| [Minimum test count](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L76) | At a fixed ceiling find the least sufficient number of tests, or reject an inadequate ceiling. | [`Profile.Partition.count_spec`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L103) |

### Finite transition systems

[Complexity table](complexity.md#finite-transition-systems)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Frontier iteration](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L186)<br>[`Profile.Network.step`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L133) | Compute exact finite maximal budgets at every state or report a failure of uniform boundedness. | [`Profile.Network.solve_some`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L196)<br>[`Profile.Network.solve_none`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L206)<br>[`Profile.Network.solve_bound`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L256) |
| [Per-state classification](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L120) | Separate starts with exact bounded rows from those with an unbounded coordinate. Counts candidates and propagation steps. | [`Profile.Network.classify_spec`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L124)<br>[`Profile.Network.classify_cost`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L145)<br>[`Profile.Network.run_cost`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L224) |
| [Per-coordinate peak](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L155) | Distinguish unreachable, unbounded and attained finite maxima for a specified coordinate. | [`Profile.Network.peak_spec`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L167)<br>[`Profile.Network.peak_cost`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L162)<br>[`Profile.Network.run_cost`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L224) |

## Advanced algorithms

### Automata and reductions

[Complexity table](complexity.md#automata-and-reductions)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Binary suffix determinization](../AlgorithmAnalysis/Advanced/Determinization.lean#L14)<br>[`LastBit.shift`](../AlgorithmAnalysis/Advanced/Determinization.lean#L21) | Testing the kth symbol from the right uses k+1 NFA states. Every equivalent DFA needs the displayed number of states, and the shift register attains it. | [`LastBit.equivalent`](../AlgorithmAnalysis/Advanced/Determinization.lean#L44)<br>[`LastBit.sharp`](../AlgorithmAnalysis/Advanced/Determinization.lean#L88) |
| [DFA equivalence](../AlgorithmAnalysis/Advanced/Product.lean#L116) | BFS labels characterize inequivalence and the proof supplies a distinguishing word shorter than the state product. The witness is existential. | [`DFACompare.short`](../AlgorithmAnalysis/Advanced/Product.lean#L98)<br>[`DFACompare.distinguish`](../AlgorithmAnalysis/Advanced/Product.lean#L136) |
| [One tape simulation](../AlgorithmAnalysis/Advanced/Tape.lean#L29) | A deterministic transition reads and writes the current cell, then moves one cell or stays put. Moving right at every step attains the bound. | [`Tape.budget`](../AlgorithmAnalysis/Advanced/Tape.lean#L37)<br>[`Tape.tight`](../AlgorithmAnalysis/Advanced/Tape.lean#L66) |
| [Independent set from three literals](../AlgorithmAnalysis/Advanced/Clauses.lean#L19) | One vertex per literal occurrence. The formula is satisfiable exactly when the graph admits m pairwise independent vertices. | [`Clauses.reduction`](../AlgorithmAnalysis/Advanced/Clauses.lean#L24)<br>[`Clauses.size`](../AlgorithmAnalysis/Advanced/Clauses.lean#L60) |
| [Vertex cover to subset sum](../AlgorithmAnalysis/Advanced/CoverSum.lean#L14)<br>[`CoverSum.digits`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L47)<br>[`CoverSum.vertex`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L91) | Nonnegative base digits count endpoints, slack and padding. The bound includes the target and leading zeros. | [`CoverSum.reduction`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L53)<br>[`CoverSum.subset`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L109)<br>[`CoverSum.output`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L124) |
| [Three colors from three literals](../AlgorithmAnalysis/Advanced/Coloring.lean#L27) | The graph has three base vertices and two per variable. Each clause introduces five auxiliary vertices and ten edges. | [`ClauseGraph.size`](../AlgorithmAnalysis/Advanced/Coloring.lean#L33)<br>[`ClauseGraph.normalize`](../AlgorithmAnalysis/Advanced/Coloring.lean#L57)<br>[`ClauseGraph.sound`](../AlgorithmAnalysis/Advanced/Coloring.lean#L72)<br>[`ClauseGraph.complete`](../AlgorithmAnalysis/Advanced/Coloring.lean#L90)<br>[`Clauses.color_reduction`](../AlgorithmAnalysis/Advanced/Clauses.lean#L100) |
| [Three peg Hanoi](../AlgorithmAnalysis/Advanced/Hanoi.lean#L26) | Arbitrary legal transfers between distinct full stacks. A potential proves the lower bound even if a large disk moves repeatedly. | [`Hanoi.transfer`](../AlgorithmAnalysis/Advanced/Hanoi.lean#L84)<br>[`Hanoi.optimal`](../AlgorithmAnalysis/Advanced/Hanoi.lean#L97) |

### Decomposition and tables

[Complexity table](complexity.md#decomposition-and-tables)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Karatsuba multiplication](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L25) | Difference form on naturals of at most $2^k$ bits. Total internal half-width is $3^k-2^k$. The bit-cell implementation is analyzed separately. | [`Karatsuba.halves`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L39)<br>[`Karatsuba.correct`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L57)<br>[`Karatsuba.count`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L76) |
| [Karatsuba bit cells](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L116)<br>[`BinaryProduct.digit`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L11)<br>[`BinaryProduct.ripple`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L24)<br>[`BinaryProduct.gap`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L78)<br>[`BinaryProduct.join`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L112) | A full multiplier on inputs of at most 2^k bits. Each ripple step uses a fixed finite truth table with six possible carries. Shifts and slices are wiring. | [`BinaryProduct.carry`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L14)<br>[`BinaryProduct.scan`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L33)<br>[`BinaryProduct.decode`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L59)<br>[`BinaryProduct.difference`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L84)<br>[`BinaryProduct.combine`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L152)<br>[`BinaryProduct.verified`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L188) |
| [Recursive Fibonacci](../AlgorithmAnalysis/Advanced/Tables.lean#L14) | Both recursive calls are charged, including leaves. | [`FibTable.naive_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L22) |
| [Two entry Fibonacci table](../AlgorithmAnalysis/Advanced/Tables.lean#L48) | Compute the same number by keeping only two consecutive entries. | [`FibTable.tabulate_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L52) |
| [Word segmentation](../AlgorithmAnalysis/Advanced/Breaks.lean#L73)<br>[`Breaks.table`](../AlgorithmAnalysis/Advanced/Breaks.lean#L56) | One dictionary lookup per candidate interval. Failure means no valid partition exists. | [`Breaks.cuts`](../AlgorithmAnalysis/Advanced/Breaks.lean#L82)<br>[`Breaks.segment`](../AlgorithmAnalysis/Advanced/Breaks.lean#L76) |
| [Tree independent set](../AlgorithmAnalysis/Advanced/Tables.lean#L80) | Binary trees with signed weights. Both parent states have attainable optimal scores. | [`TreePacking.solve_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L92) |
| [Line breaking](../AlgorithmAnalysis/Advanced/Breaks.lean#L56) | One score and preceding break per reachable prefix. Arbitrary signed interval penalties and forbidden lines are allowed. | [`Breaks.cell_spec`](../AlgorithmAnalysis/Advanced/Breaks.lean#L30)<br>[`Breaks.exact`](../AlgorithmAnalysis/Advanced/Breaks.lean#L58) |
| [Radix two FFT](../AlgorithmAnalysis/Advanced/Butterfly.lean#L33) | Evaluate at a grid with the stated square and opposite identities. Both outputs share a single butterfly. | [`RadixTwo.parity`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L15)<br>[`RadixTwo.correct`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L46)<br>[`RadixTwo.cost`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L65) |
| [Strassen multiplication](../AlgorithmAnalysis/Advanced/Strassen.lean#L52)<br>[`Strassen.step`](../AlgorithmAnalysis/Advanced/Strassen.lean#L19) | Recursively nest two-by-two block matrices over any ring. | [`Strassen.lift_exact`](../AlgorithmAnalysis/Advanced/Strassen.lean#L34)<br>[`Strassen.exact_count`](../AlgorithmAnalysis/Advanced/Strassen.lean#L58) |
| [Discrete Frechet distance](../AlgorithmAnalysis/Advanced/Frechet.lean#L26) | A threshold is met precisely when a monotone coupling exists. Arbitrary natural dissimilarities are allowed. | [`Frechet.exact`](../AlgorithmAnalysis/Advanced/Frechet.lean#L28) |

### Amortization and sharing

[Complexity table](complexity.md#amortization-and-sharing)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Doubling arrays](../AlgorithmAnalysis/Advanced/Amortized.lean#L14) | Capacity starts at one. Copy count equals current capacity minus one. A full buffer incurs a linear spike. | [`Doubling.invariant`](../AlgorithmAnalysis/Advanced/Amortized.lean#L20)<br>[`Doubling.strict`](../AlgorithmAnalysis/Advanced/Amortized.lean#L36)<br>[`Doubling.full`](../AlgorithmAnalysis/Advanced/Amortized.lean#L40)<br>[`Doubling.spike`](../AlgorithmAnalysis/Advanced/Amortized.lean#L50) |
| [Binomial heap insertion](../AlgorithmAnalysis/Advanced/Amortized.lean#L107)<br>[`RankCarry.insert`](../AlgorithmAnalysis/Advanced/Amortized.lean#L65) | Rank occupancy under consecutive insertions from empty. Payload comparisons outside linking are excluded. | [`RankCarry.pop_mass`](../AlgorithmAnalysis/Advanced/Amortized.lean#L84)<br>[`RankCarry.insert_exact`](../AlgorithmAnalysis/Advanced/Amortized.lean#L101)<br>[`RankCarry.build_exact`](../AlgorithmAnalysis/Advanced/Amortized.lean#L111) |
| [Persistent range products](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47)<br>[`SegmentTree.query`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | An in-range update copies one path, retaining the other child at each branch. Both versions answer arbitrary interval queries. | [`SegmentTree.path_copy`](../AlgorithmAnalysis/Advanced/Persistence.lean#L19)<br>[`SegmentTree.versions`](../AlgorithmAnalysis/Advanced/Persistence.lean#L40) |

### Finite sample bounds

[Complexity table](complexity.md#finite-sample-bounds)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Freivalds verification](../AlgorithmAnalysis/Advanced/Freivalds.lean#L87) | All correct products pass. Uniform independent bit vectors give error at most $2^{-r}$ over any ring. | [`Freivalds.test_spec`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L94)<br>[`Freivalds.complete`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L108)<br>[`Freivalds.sound`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L111)<br>[`Freivalds.cost`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L101) |
| [Bloom filter lookup](../AlgorithmAnalysis/Advanced/Bloom.lean#L17) | For m slots and x occupied, the false-positive fraction is $(x/m)^k$. Average the conditional expression over table seeds. | [`Bloom.correct`](../AlgorithmAnalysis/Advanced/Bloom.lean#L25)<br>[`Bloom.totals`](../AlgorithmAnalysis/Advanced/Bloom.lean#L51)<br>[`Bloom.mixture`](../AlgorithmAnalysis/Advanced/Bloom.lean#L72) |
| [Chained lookup](../AlgorithmAnalysis/Advanced/Hashing.lean#L33) | Absent query against n keys under a uniform universal family with m buckets. | [`Hashing.budget`](../AlgorithmAnalysis/Advanced/Hashing.lean#L23)<br>[`Hashing.chaining`](../AlgorithmAnalysis/Advanced/Hashing.lean#L36) |
| [Two level perfect hashing](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L229)<br>[`PerfectHash.construction`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L198)<br>[`PerfectHash.cells`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L150) | Independent universal seeds, n headers and twice the squared bucket size in slots. At most $7n$ records in total and at most two reads per lookup. A trial charges slot initialization and key insertion. | [`PerfectHash.collisions`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L25)<br>[`PerfectHash.energy`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L48)<br>[`PerfectHash.first`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L77)<br>[`PerfectHash.second`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L93)<br>[`PerfectHash.retry`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L119)<br>[`PerfectHash.accept`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L137)<br>[`PerfectHash.construct`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L188)<br>[`PerfectHash.expected`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L204)<br>[`PerfectHash.address`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L172)<br>[`PerfectHash.realize`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L236)<br>[`PerfectHash.space`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L278)<br>[`Hashing.fks`](../AlgorithmAnalysis/Advanced/Hashing.lean#L55) |
| [Count Min sketch](../AlgorithmAnalysis/Advanced/Hashing.lean#L113)<br>[`Hashing.counters`](../AlgorithmAnalysis/Advanced/Hashing.lean#L93)<br>[`Hashing.add`](../AlgorithmAnalysis/Advanced/Hashing.lean#L96) | The minimum never underestimates. Width at least $2a$ and r independent rows bound the chance of exceeding the other-key mass divided by a. The table has exactly r times the width counters. | [`Hashing.update`](../AlgorithmAnalysis/Advanced/Hashing.lean#L100)<br>[`Hashing.row`](../AlgorithmAnalysis/Advanced/Hashing.lean#L119)<br>[`Hashing.count_min`](../AlgorithmAnalysis/Advanced/Hashing.lean#L67)<br>[`Hashing.sketch`](../AlgorithmAnalysis/Advanced/Hashing.lean#L127) |

### Search and optimization

[Complexity table](complexity.md#search-and-optimization)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Ford Fulkerson path choice](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L27)<br>[`Diamond.send`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L33) | Outer capacities U and one unit cross arc. Two augmentations suffice, and alternating residual paths attain the maximum. | [`Diamond.augment`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L39)<br>[`Diamond.bound`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L49)<br>[`Diamond.alternating`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L59)<br>[`Diamond.extremes`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L68) |
| [Hop limited shortest walks](../AlgorithmAnalysis/Advanced/Layered.lean#L44) | Synchronous layers handle signed weights, negative cycles and repeated arcs. | [`HopLimit.exact`](../AlgorithmAnalysis/Advanced/Layered.lean#L52)<br>[`HopLimit.cost`](../AlgorithmAnalysis/Advanced/Layered.lean#L83) |
| [Regular language constrained BFS](../AlgorithmAnalysis/Advanced/Product.lean#L24) | Product labels characterize admissible walks within any hop limit. Parallel entries count separately. | [`ProductWalk.answer`](../AlgorithmAnalysis/Advanced/Product.lean#L49)<br>[`ProductWalk.size`](../AlgorithmAnalysis/Advanced/Product.lean#L64)<br>[`ProductWalk.visits`](../AlgorithmAnalysis/Advanced/Product.lean#L74) |
| [Primal dual LP certificates](../AlgorithmAnalysis/Advanced/Duality.lean#L40) | Feasible equal objectives imply optimality on both sides over ordered commutative rings. | [`LinearCertificate.weak`](../AlgorithmAnalysis/Advanced/Duality.lean#L24)<br>[`LinearCertificate.optimal`](../AlgorithmAnalysis/Advanced/Duality.lean#L56)<br>[`LinearCertificate.exact_cost`](../AlgorithmAnalysis/Advanced/Duality.lean#L50) |
| [Weighted vertex cover rounding](../AlgorithmAnalysis/Advanced/Duality.lean#L65) | Threshold one half covers every edge at no more than twice the feasible fractional cost for nonnegative weights. | [`HalfCover.cover`](../AlgorithmAnalysis/Advanced/Duality.lean#L67) |
| [List scheduling](../AlgorithmAnalysis/Advanced/Scheduling.lean#L42) | Any least-loaded tie breaking on p identical machines gives the factor $2-1/p$ against every feasible assignment, in any job order. | [`ListSchedule.jobs`](../AlgorithmAnalysis/Advanced/Scheduling.lean#L49)<br>[`ListSchedule.guarantee`](../AlgorithmAnalysis/Advanced/Scheduling.lean#L55)<br>[`ListSchedule.ratio`](../AlgorithmAnalysis/Advanced/Scheduling.lean#L78) |

### Selection and summaries

[Complexity table](complexity.md#selection-and-summaries)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Uniform pivot Quicksort](../AlgorithmAnalysis/Advanced/QuickMean.lean#L17) | Expected partition comparisons in the uniform-rank recursion for distinct keys. The fuel may be any number at least n. | [`PivotMean.prefix_sum`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L29)<br>[`PivotMean.reflect`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L40)<br>[`PivotMean.exact`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L45) |
| [Subset sum by convolution](../AlgorithmAnalysis/Advanced/Convolution.lean#L23) | Nonnegative inputs and exact natural coefficients. Truncating above the target preserves every attainable sum at or below it. | [`SumProduct.merge`](../AlgorithmAnalysis/Advanced/Convolution.lean#L25) |
| [Wildcard correlations](../AlgorithmAnalysis/Advanced/Convolution.lean#L52) | Three exact correlations characterize matches with zero as wildcard on either side. | [`Wildcard.match_iff`](../AlgorithmAnalysis/Advanced/Convolution.lean#L55) |
| [Batched wildcard FFT](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L159)<br>[`FastWildcard.corr`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L65)<br>[`FastWildcard.batch`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L151)<br>[`FastWildcard.block`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L112)<br>[`FastWildcard.depth`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L128) | Both sides may contain wildcards. The text is extended arbitrarily after n. A characteristic-zero field, exact equality and tables of coherent primitive dyadic roots and inverses are supplied. | [`FastWildcard.grid`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L27)<br>[`FastWildcard.reverse_grid`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L37)<br>[`FastWildcard.orthogonal`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L45)<br>[`FastWildcard.recover`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L82)<br>[`FastWildcard.at_offset`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L117)<br>[`FastWildcard.capacity`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L129)<br>[`FastWildcard.butterflies`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L143)<br>[`FastWildcard.covered`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L162)<br>[`FastWildcard.match_iff`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L167)<br>[`FastWildcard.price`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L184)<br>[`FastWildcard.total`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L197) |
| [Rabin Karp verification](../AlgorithmAnalysis/Advanced/Convolution.lean#L82)<br>[`Rolling.work`](../AlgorithmAnalysis/Advanced/Convolution.lean#L100) | Four arithmetic operations with cached leading weight. All-equal texts and patterns attain the verification bound. | [`Rolling.update`](../AlgorithmAnalysis/Advanced/Convolution.lean#L84)<br>[`Rolling.worst`](../AlgorithmAnalysis/Advanced/Convolution.lean#L105)<br>[`Rolling.sharp`](../AlgorithmAnalysis/Advanced/Convolution.lean#L120) |
| [Heavy light decomposition](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L133)<br>[`ChainQueries.pieces`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L39)<br>[`ChainQueries.evaluate`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L114) | Given the heavy-first numbering and head, parent and size arrays, head jumps extract the intervals on each side of the common ancestor. Each side returns its ordered product. | [`ChainQueries.layout`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L50)<br>[`ChainQueries.extract`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L84)<br>[`ChainQueries.ranges`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L121)<br>[`ChainQueries.path_product`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L136)<br>[`ChainQueries.two_sides`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L152)<br>[`Heavy.bound`](../AlgorithmAnalysis/Advanced/Heavy.lean#L19)<br>[`Heavy.sharp`](../AlgorithmAnalysis/Advanced/Heavy.lean#L28)<br>[`Heavy.chain_count`](../AlgorithmAnalysis/Advanced/Heavy.lean#L90) |
| [MinHash](../AlgorithmAnalysis/Advanced/MinHash.lean#L54) | One shared uniform permutation. Collision probability equals intersection size divided by union size when both sets are nonempty. | [`MinHash.exchange`](../AlgorithmAnalysis/Advanced/MinHash.lean#L35)<br>[`MinHash.joint`](../AlgorithmAnalysis/Advanced/MinHash.lean#L58)<br>[`MinHash.jaccard`](../AlgorithmAnalysis/Advanced/MinHash.lean#L86) |
| [Misra Gries](../AlgorithmAnalysis/Advanced/Counters.lean#L29) | All frequencies above n divided by k survive. Space counts positive entries of the abstract counter map, excluding proof state. | [`MisraGries.invariant`](../AlgorithmAnalysis/Advanced/Counters.lean#L36)<br>[`MisraGries.heavy`](../AlgorithmAnalysis/Advanced/Counters.lean#L87) |
| [Two table cuckoo lookup](../AlgorithmAnalysis/Advanced/TwoTables.lean#L19) | Three keys sharing a pair of slots cannot all be inserted, even with arbitrary table sizes. Every unsuccessful lookup attains the upper bound. | [`Cuckoo.lookup`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L22)<br>[`Cuckoo.impossible`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L27)<br>[`Cuckoo.rebuild`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L34) |

### Parsing and optimization

[Complexity table](complexity.md#parsing-and-optimization)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [CYK chart](../AlgorithmAnalysis/Advanced/CYK.lean#L86) | With the terminal relation supplied, a padded rectangular chart holds $vn^2$ Boolean cells. It recognizes nonempty spans by the CNF derivation relation. | [`CYK.cell_ok`](../AlgorithmAnalysis/Advanced/CYK.lean#L46)<br>[`CYK.exact`](../AlgorithmAnalysis/Advanced/CYK.lean#L88)<br>[`CYK.storage`](../AlgorithmAnalysis/Advanced/CYK.lean#L96) |
| [Merge inversion count](../AlgorithmAnalysis/Advanced/Inversions.lean#L97) | Strict inversions counted even with repeated keys. A descending input has every possible inversion. | [`InversionCount.spec`](../AlgorithmAnalysis/Advanced/Inversions.lean#L55)<br>[`InversionCount.correct`](../AlgorithmAnalysis/Advanced/Inversions.lean#L99)<br>[`InversionCount.decreasing`](../AlgorithmAnalysis/Advanced/Inversions.lean#L130) |
| [Held Karp tour](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L121) | Return a minimizing tour with signed directed weights on a complete graph. Excludes mask sorting, lookup and route copying. | [`HeldKarp.possible`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L27)<br>[`HeldKarp.cell_spec`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L45)<br>[`HeldKarp.build_spec`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L83)<br>[`HeldKarp.exact`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L125) |
| [Earliest due date](../AlgorithmAnalysis/Advanced/DueDates.lean#L66) | On one machine with all jobs available, the sorted schedule meets every maximum lateness bound feasible in any permutation, even a negative one. | [`DueDates.necessary`](../AlgorithmAnalysis/Advanced/DueDates.lean#L26)<br>[`DueDates.sufficient`](../AlgorithmAnalysis/Advanced/DueDates.lean#L49)<br>[`DueDates.optimal`](../AlgorithmAnalysis/Advanced/DueDates.lean#L68) |
| [Array heap construction](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L40)<br>[`HeapBuild.sift`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L19)<br>[`HeapBuild.descending`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L123)<br>[`HeapBuild.up`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L72) | Bottom-up sifting is linear. Inserting n through 1 maintains min-heap order and performs the sum of binary floor logarithms in upward exchanges. | [`HeapBuild.path`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L28)<br>[`HeapBuild.account`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L49)<br>[`HeapBuild.bottom_up`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L65)<br>[`HeapBuild.ascend`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L81)<br>[`HeapBuild.run`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L130)<br>[`HeapBuild.repeated`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L143)<br>[`HeapPaths.floyd`](../AlgorithmAnalysis/Advanced/HeapPaths.lean#L64)<br>[`HeapPaths.log_cost`](../AlgorithmAnalysis/Advanced/HeapPaths.lean#L74) |
| [Farthest first centers](../AlgorithmAnalysis/Advanced/Centers.lean#L27) | Factor two against any k-center cover. The first center and ties are arbitrary. Distance evaluations are cached across steps. | [`Centers.far`](../AlgorithmAnalysis/Advanced/Centers.lean#L23)<br>[`Centers.run_spec`](../AlgorithmAnalysis/Advanced/Centers.lean#L41)<br>[`Centers.approximation`](../AlgorithmAnalysis/Advanced/Centers.lean#L71) |
| [Weighted Max Cut](../AlgorithmAnalysis/Advanced/MaxCut.lean#L67) | Under uniform independent sides the expected cut is half the edge weight. Greedy assignment attains at least that much for loopless ordered adjacency rows. | [`MaxCut.expectation`](../AlgorithmAnalysis/Advanced/MaxCut.lean#L113)<br>[`MaxCut.guarantee`](../AlgorithmAnalysis/Advanced/MaxCut.lean#L74) |

### Storage and matching

[Complexity table](complexity.md#storage-and-matching)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Compact suffix tree](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L20)<br>[`SuffixSpace.readEdge`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L16)<br>[`SuffixSpace.radix`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L25)<br>[`SuffixSpace.nodes`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L23)<br>[`SuffixSpace.leaves`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L27) | For every nonempty text with a unique terminator, a tree with explicit intervals spells every nonempty suffix exactly once and has distinct first symbols at each branch. This is a storage bound. | [`SuffixSpace.compact`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L31)<br>[`SuffixSpace.storage`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L43)<br>[`SuffixSpace.separate`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L42)<br>[`SuffixSpace.branch`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L54)<br>[`SuffixSpace.create`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L74)<br>[`SuffixSpace.index`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L169) |
| [Red black height](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L67)<br>[`RedBlackHeight.size`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L63) | Height under equal black height and no consecutive red nodes. The rotation budgets for updates remain open. | [`RedBlackHeight.bounds`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L79)<br>[`RedBlackHeight.logarithmic`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L86) |
| [B tree lookup](../AlgorithmAnalysis/Advanced/Blocks.lean#L37) | Leaf-oriented B-tree with one block per node and correct separators. Every nonroot branch has B to 2B children. One read per level including the leaf. | [`BlockTree.exact`](../AlgorithmAnalysis/Advanced/Blocks.lean#L41)<br>[`BlockTree.capacity`](../AlgorithmAnalysis/Advanced/Blocks.lean#L58)<br>[`BlockTree.logarithmic`](../AlgorithmAnalysis/Advanced/Blocks.lean#L81) |
| [Gale Shapley proposals](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L20)<br>[`Deferred.free`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L23) | Every sequential run respects the bound. Under strict complete preferences it extends to a stable assignment optimal for every proposer. | [`Deferred.invariant`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L32)<br>[`Deferred.before_last`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L77)<br>[`Deferred.proposals`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L86)<br>[`Deferred.terminate`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L116)<br>[`Deferred.proposer_optimal`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L153) |

### Approximation and verification

[Complexity table](complexity.md#approximation-and-verification)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Polynomial identity testing](../AlgorithmAnalysis/Advanced/Identity.lean#L18) | Mathlib supplies the one-trial Schwartz–Zippel bound. The independent transcript proof applies over integral domains. Use a nonempty sample set of size q and difference degree d. | [`IdentityTest.complete`](../AlgorithmAnalysis/Advanced/Identity.lean#L22)<br>[`IdentityTest.transcripts`](../AlgorithmAnalysis/Advanced/Identity.lean#L26)<br>[`IdentityTest.sound`](../AlgorithmAnalysis/Advanced/Identity.lean#L32) |
| [Value scaled knapsack](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L103) | After excluding individually infeasible items, discard a minimum scaled value to obtain the required weight reduction. The returned profit is at least $(1-1/d)$ times optimum for positive integer d. | [`ProfitScaling.inverse_exact`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L28)<br>[`ProfitScaling.rounding`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L82)<br>[`ProfitScaling.approximation`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L107) |

### Terminal separation

[Complexity table](complexity.md#terminal-separation)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Minimum isolating cuts](../AlgorithmAnalysis/Advanced/Isolation.lean#L157)<br>[`Isolation.region`](../AlgorithmAnalysis/Advanced/Isolation.lean#L48)<br>[`Isolation.cut`](../AlgorithmAnalysis/Advanced/Isolation.lean#L22) | Query a minimum cut for each terminal code bit and one cut on the disjoint union of restricted copies. The proof assumes exact constrained cut oracles. It counts calls only, with no size bound on the last network. | [`Isolation.codes`](../AlgorithmAnalysis/Advanced/Isolation.lean#L18)<br>[`Isolation.submodular`](../AlgorithmAnalysis/Advanced/Isolation.lean#L26)<br>[`Isolation.symmetric`](../AlgorithmAnalysis/Advanced/Isolation.lean#L36)<br>[`Isolation.disjoint`](../AlgorithmAnalysis/Advanced/Isolation.lean#L51)<br>[`Isolation.localize`](../AlgorithmAnalysis/Advanced/Isolation.lean#L80)<br>[`Isolation.optimal`](../AlgorithmAnalysis/Advanced/Isolation.lean#L110)<br>[`Isolation.batch`](../AlgorithmAnalysis/Advanced/Isolation.lean#L127)<br>[`Isolation.calls`](../AlgorithmAnalysis/Advanced/Isolation.lean#L162) |
| [Multiway cut partition](../AlgorithmAnalysis/Advanced/Multiway.lean#L44) | Drop a most expensive minimum isolating cut. Overlap is allowed. The returned partition costs at most $2-2/k$ times any feasible partition for k at least two. | [`Multiway.twice`](../AlgorithmAnalysis/Advanced/Multiway.lean#L24)<br>[`Multiway.feasible`](../AlgorithmAnalysis/Advanced/Multiway.lean#L49)<br>[`Multiway.union_bound`](../AlgorithmAnalysis/Advanced/Multiway.lean#L58)<br>[`Multiway.ratio`](../AlgorithmAnalysis/Advanced/Multiway.lean#L77) |

### Sampling and contraction

[Complexity table](complexity.md#sampling-and-contraction)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Uniform reservoir](../AlgorithmAnalysis/Advanced/Reservoir.lean#L16)<br>[`Reservoir.ways`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L47)<br>[`Reservoir.histories`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L74) | The reservoir contains k stream indices after initialization. Each k-subset after d further arrivals has exactly d! random histories. | [`Reservoir.stored`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L18)<br>[`Reservoir.reverse_step`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L21)<br>[`Reservoir.uniform`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L51)<br>[`Reservoir.normalization`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L78)<br>[`Reservoir.probability`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L86) |
| [Random contraction](../AlgorithmAnalysis/Advanced/Contraction.lean#L93)<br>[`Contraction.live`](../AlgorithmAnalysis/Advanced/Contraction.lean#L17)<br>[`Contraction.merge`](../AlgorithmAnalysis/Advanced/Contraction.lean#L18) | With n vertices and a positive minimum cut, a uniform contraction trial preserves any fixed minimum cut with probability at least 2/(n(n−1)). Parallel edges have separate indices. | [`Contraction.shrink`](../AlgorithmAnalysis/Advanced/Contraction.lean#L23)<br>[`Contraction.safe`](../AlgorithmAnalysis/Advanced/Contraction.lean#L44)<br>[`Contraction.degree_sum`](../AlgorithmAnalysis/Advanced/Contraction.lean#L55)<br>[`Contraction.edges`](../AlgorithmAnalysis/Advanced/Contraction.lean#L79)<br>[`Contraction.karger`](../AlgorithmAnalysis/Advanced/Contraction.lean#L99)<br>[`Contraction.initial`](../AlgorithmAnalysis/Advanced/Contraction.lean#L133) |
| [Boruvka edge scans](../AlgorithmAnalysis/Advanced/Boruvka.lean#L62) | Every active component chooses another component and contracts its chosen edge. At most twice the original number of active components are visited over the run. Label maintenance is charged separately. | [`Boruvka.half`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L20)<br>[`Boruvka.cost`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L43)<br>[`Boruvka.scans`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L52)<br>[`Boruvka.total`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L64) |
| [Nearest neighbor by split planes](../AlgorithmAnalysis/Advanced/KDTree.lean#L117)<br>[`KDTree.build`](../AlgorithmAnalysis/Advanced/KDTree.lean#L62) | At the origin every median split is too close to prune. The points have distinct coordinates and lie on the rational unit circle. This concerns split-plane pruning. | [`KDTree.unit`](../AlgorithmAnalysis/Advanced/KDTree.lean#L18)<br>[`KDTree.inside`](../AlgorithmAnalysis/Advanced/KDTree.lean#L24)<br>[`KDTree.distinct`](../AlgorithmAnalysis/Advanced/KDTree.lean#L51)<br>[`KDTree.interval`](../AlgorithmAnalysis/Advanced/KDTree.lean#L87)<br>[`KDTree.balanced`](../AlgorithmAnalysis/Advanced/KDTree.lean#L98)<br>[`KDTree.visit`](../AlgorithmAnalysis/Advanced/KDTree.lean#L130)<br>[`KDTree.worst`](../AlgorithmAnalysis/Advanced/KDTree.lean#L144) |
| [LRU and optimal paging](../AlgorithmAnalysis/Advanced/Paging.lean#L22)<br>[`Paging.touch`](../AlgorithmAnalysis/Advanced/Paging.lean#L20)<br>[`Paging.cache`](../AlgorithmAnalysis/Advanced/Paging.lean#L17) | Timestamp LRU against every demand-paging schedule with a common capacity. If p pages are shared at the front of the recency order and the comparator starts with b pages, the additive term is b−p. It vanishes for empty caches. | [`Paging.tick`](../AlgorithmAnalysis/Advanced/Paging.lean#L30)<br>[`Paging.capacity`](../AlgorithmAnalysis/Advanced/Paging.lean#L43)<br>[`Paging.resident`](../AlgorithmAnalysis/Advanced/Paging.lean#L61)<br>[`Paging.extend`](../AlgorithmAnalysis/Advanced/Paging.lean#L74)<br>[`Paging.compare`](../AlgorithmAnalysis/Advanced/Paging.lean#L94)<br>[`Paging.competitive`](../AlgorithmAnalysis/Advanced/Paging.lean#L118) |

### Sequence and packing bounds

[Complexity table](complexity.md#sequence-and-packing-bounds)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Kasai longest common prefixes](../AlgorithmAnalysis/Advanced/Kasai.lean#L87)<br>[`Kasai.lcp`](../AlgorithmAnalysis/Advanced/Kasai.lean#L14)<br>[`Kasai.tests`](../AlgorithmAnalysis/Advanced/Kasai.lean#L18) | Predecessor access through the inverse suffix array, with the empty suffix as sentinel. Repeating one symbol gives a sum of n(n−1)/2 adjacent prefix lengths. | [`Kasai.offset`](../AlgorithmAnalysis/Advanced/Kasai.lean#L22)<br>[`Kasai.interval`](../AlgorithmAnalysis/Advanced/Kasai.lean#L45)<br>[`Kasai.carry`](../AlgorithmAnalysis/Advanced/Kasai.lean#L66)<br>[`Kasai.amortized`](../AlgorithmAnalysis/Advanced/Kasai.lean#L96)<br>[`Kasai.linear`](../AlgorithmAnalysis/Advanced/Kasai.lean#L107)<br>[`Kasai.quadratic`](../AlgorithmAnalysis/Advanced/Kasai.lean#L157) |
| [Weighted greedy set cover](../AlgorithmAnalysis/Advanced/SetCover.lean#L47)<br>[`SetCover.family`](../AlgorithmAnalysis/Advanced/SetCover.lean#L104) | Any comparison cover of maximum set size d gives an H_d bound. A single universal set and d singletons attain the harmonic ratio with adversarial ties. | [`SetCover.harmonic_gain`](../AlgorithmAnalysis/Advanced/SetCover.lean#L13)<br>[`SetCover.logarithmic`](../AlgorithmAnalysis/Advanced/SetCover.lean#L28)<br>[`SetCover.amortized`](../AlgorithmAnalysis/Advanced/SetCover.lean#L64)<br>[`SetCover.ratio`](../AlgorithmAnalysis/Advanced/SetCover.lean#L91)<br>[`SetCover.peel`](../AlgorithmAnalysis/Advanced/SetCover.lean#L107)<br>[`SetCover.tight`](../AlgorithmAnalysis/Advanced/SetCover.lean#L135) |
| [First fit decreasing](../AlgorithmAnalysis/Advanced/FirstFit.lean#L18)<br>[`FirstFit.place`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L14)<br>[`FirstFit.price`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L68) | Using integral sizes and a common capacity, the result is a permutation packed in valid bins. It uses at most the ceiling of three halves the bin count of any feasible packing. | [`FirstFit.insert_ok`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L24)<br>[`FirstFit.feasible`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L47)<br>[`FirstFit.opens`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L56)<br>[`FirstFit.per_bin`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L70)<br>[`FirstFit.crowded`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L96)<br>[`FirstFit.dense`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L122)<br>[`FirstFit.approximation`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L164) |
| [Nuts and bolts](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L144)<br>[`NutsBolts.nuts`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L16)<br>[`NutsBolts.bolts`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L18) | Cross comparisons with distinct hidden sizes. The rank bijection turns a uniformly chosen nut into a uniform split. Each three-way test is shared between the partition buckets. | [`NutsBolts.split`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L39)<br>[`NutsBolts.exists_matching`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L82)<br>[`NutsBolts.correct`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L95)<br>[`NutsBolts.ranks`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L121)<br>[`NutsBolts.identity`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L150)<br>[`NutsBolts.exact`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L184)<br>[`NutsBolts.harmonic_bound`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L204)<br>[`NutsBolts.logarithmic`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L224) |
| [Groups of five](../AlgorithmAnalysis/Advanced/Five.lean#L112)<br>[`Five.left`](../AlgorithmAnalysis/Advanced/Five.lean#L14)<br>[`Five.right`](../AlgorithmAnalysis/Advanced/Five.lean#L15) | Distinct keys, disjoint complete groups, all-pairs comparison in each group and on inputs of size at most 60. Every valid rank admits a run and every run is correct. | [`Five.rank`](../AlgorithmAnalysis/Advanced/Five.lean#L18)<br>[`Five.group`](../AlgorithmAnalysis/Advanced/Five.lean#L32)<br>[`Five.groups`](../AlgorithmAnalysis/Advanced/Five.lean#L43)<br>[`Five.charge`](../AlgorithmAnalysis/Advanced/Five.lean#L56)<br>[`Five.discard`](../AlgorithmAnalysis/Advanced/Five.lean#L82)<br>[`Five.budget`](../AlgorithmAnalysis/Advanced/Five.lean#L127)<br>[`Five.lift_left`](../AlgorithmAnalysis/Advanced/Five.lean#L135)<br>[`Five.lift_right`](../AlgorithmAnalysis/Advanced/Five.lean#L142)<br>[`Five.verified`](../AlgorithmAnalysis/Advanced/Five.lean#L154)<br>[`Five.terminate`](../AlgorithmAnalysis/Advanced/Five.lean#L176) |
| [FIFO relaxation on a positive DAG](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L79)<br>[`QueuePaths.graph`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L27)<br>[`QueuePaths.initial`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L192) | A descending chain repeatedly improves one hub and all its leaves. Each walk of the queue has the same count. | [`QueuePaths.dag`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L38)<br>[`QueuePaths.distinct`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L251)<br>[`QueuePaths.closed`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L263)<br>[`QueuePaths.size`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L62)<br>[`QueuePaths.rounds`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L141)<br>[`QueuePaths.quadratic`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L194)<br>[`QueuePaths.unique`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L210) |

### Automaton simulation

[Complexity table](complexity.md#automaton-simulation)

| Algorithm and source | Correctness and cost | Proof or certificate |
| --- | --- | --- |
| [Regular expression simulation](../AlgorithmAnalysis/Advanced/Regex.lean#L283)<br>[`Regex.states`](../AlgorithmAnalysis/Advanced/Regex.lean#L42)<br>[`Regex.next`](../AlgorithmAnalysis/Advanced/Regex.lean#L48)<br>[`Regex.explore`](../AlgorithmAnalysis/Advanced/Regex.lean#L201) | The continuation automaton for an expression of size r has r+1 state entries and at most 2r arcs. Each state at each input offset is expanded at most once even with nullable stars. | [`Regex.count`](../AlgorithmAnalysis/Advanced/Regex.lean#L56)<br>[`Regex.degree`](../AlgorithmAnalysis/Advanced/Regex.lean#L59)<br>[`Regex.closed`](../AlgorithmAnalysis/Advanced/Regex.lean#L69)<br>[`Regex.push`](../AlgorithmAnalysis/Advanced/Regex.lean#L114)<br>[`Regex.pull`](../AlgorithmAnalysis/Advanced/Regex.lean#L133)<br>[`Regex.language`](../AlgorithmAnalysis/Advanced/Regex.lean#L174)<br>[`Regex.pool_size`](../AlgorithmAnalysis/Advanced/Regex.lean#L182)<br>[`Regex.search`](../AlgorithmAnalysis/Advanced/Regex.lean#L216)<br>[`Regex.simulation`](../AlgorithmAnalysis/Advanced/Regex.lean#L286)<br>[`Regex.compilation`](../AlgorithmAnalysis/Advanced/Regex.lean#L304) |
| [Dense van Emde Boas predecessor](../AlgorithmAnalysis/Advanced/Universe.lean#L39)<br>[`Universe.build`](../AlgorithmAnalysis/Advanced/Universe.lean#L28)<br>[`Universe.space`](../AlgorithmAnalysis/Advanced/Universe.lean#L170) | For U equal to two raised to a power of two, every query in the universe follows exactly one recursive call at each level. The full arrays use at most 6(U−1)−5 words. | [`Universe.square`](../AlgorithmAnalysis/Advanced/Universe.lean#L14)<br>[`Universe.cutoff`](../AlgorithmAnalysis/Advanced/Universe.lean#L57)<br>[`Universe.from_cluster`](../AlgorithmAnalysis/Advanced/Universe.lean#L66)<br>[`Universe.from_summary`](../AlgorithmAnalysis/Advanced/Universe.lean#L84)<br>[`Universe.correct`](../AlgorithmAnalysis/Advanced/Universe.lean#L130)<br>[`Universe.linear`](../AlgorithmAnalysis/Advanced/Universe.lean#L174)<br>[`Universe.cost`](../AlgorithmAnalysis/Advanced/Universe.lean#L193) |
| [Optimal binary search tree](../AlgorithmAnalysis/Advanced/Knuth.lean#L160)<br>[`Knuth.trials`](../AlgorithmAnalysis/Advanced/Knuth.lean#L195)<br>[`Knuth.build`](../AlgorithmAnalysis/Advanced/Knuth.lean#L44) | Nonnegative rational search weights and leftmost ties. The restricted interval returns the same root as a full scan on every subproblem. | [`Knuth.rule`](../AlgorithmAnalysis/Advanced/Knuth.lean#L60)<br>[`Knuth.split`](../AlgorithmAnalysis/Advanced/Knuth.lean#L86)<br>[`Knuth.quadrangle`](../AlgorithmAnalysis/Advanced/Knuth.lean#L104)<br>[`Knuth.right`](../AlgorithmAnalysis/Advanced/Knuth.lean#L128)<br>[`Knuth.left`](../AlgorithmAnalysis/Advanced/Knuth.lean#L139)<br>[`Knuth.bounds`](../AlgorithmAnalysis/Advanced/Knuth.lean#L153)<br>[`Knuth.optimal`](../AlgorithmAnalysis/Advanced/Knuth.lean#L164)<br>[`Knuth.telescope`](../AlgorithmAnalysis/Advanced/Knuth.lean#L181)<br>[`Knuth.quadratic`](../AlgorithmAnalysis/Advanced/Knuth.lean#L197) |
| [Exponential weights](../AlgorithmAnalysis/Advanced/Weights.lean#L65)<br>[`Weights.update`](../AlgorithmAnalysis/Advanced/Weights.lean#L27)<br>[`Weights.rate`](../AlgorithmAnalysis/Advanced/Weights.lean#L102) | Full-information losses in the unit interval. The bound retains the cumulative second moment before specializing the learning rate to the number of rounds. The chosen rate gives regret at most the square root of twice the horizon times the natural logarithm of the number of experts. | [`Weights.envelope`](../AlgorithmAnalysis/Advanced/Weights.lean#L17)<br>[`Weights.step`](../AlgorithmAnalysis/Advanced/Weights.lean#L35)<br>[`Weights.regret`](../AlgorithmAnalysis/Advanced/Weights.lean#L75)<br>[`Weights.bounded`](../AlgorithmAnalysis/Advanced/Weights.lean#L87)<br>[`Weights.tuned`](../AlgorithmAnalysis/Advanced/Weights.lean#L104) |
| [Randomized MAX SAT rounding](../AlgorithmAnalysis/Advanced/Rounding.lean#L132)<br>[`Rounding.mass`](../AlgorithmAnalysis/Advanced/Rounding.lean#L18)<br>[`Rounding.sat`](../AlgorithmAnalysis/Advanced/Rounding.lean#L22) | Independent rounding gives at least 1−1/e of the fractional objective for normalized clauses. Mixing it equally with a fair assignment gives 3/4, with no independence requirement between clauses. | [`Rounding.total`](../AlgorithmAnalysis/Advanced/Rounding.lean#L25)<br>[`Rounding.identity`](../AlgorithmAnalysis/Advanced/Rounding.lean#L30)<br>[`Rounding.chord`](../AlgorithmAnalysis/Advanced/Rounding.lean#L56)<br>[`Rounding.guarantee`](../AlgorithmAnalysis/Advanced/Rounding.lean#L66)<br>[`Rounding.mix`](../AlgorithmAnalysis/Advanced/Rounding.lean#L98)<br>[`Rounding.weighted`](../AlgorithmAnalysis/Advanced/Rounding.lean#L143)<br>[`Rounding.exists_assignment`](../AlgorithmAnalysis/Advanced/Rounding.lean#L156) |
| [Shifting unit squares](../AlgorithmAnalysis/Advanced/Shifts.lean#L94)<br>[`Shifts.choices`](../AlgorithmAnalysis/Advanced/Shifts.lean#L119)<br>[`Shifts.part`](../AlgorithmAnalysis/Advanced/Shifts.lean#L145) | Try k diagonal grid shifts for axis-parallel unit squares with disjoint interiors. A single output retains at least (k−2)/k of any packing. Each cell needs only subsets of size at most k squared. | [`Shifts.apart`](../AlgorithmAnalysis/Advanced/Shifts.lean#L36)<br>[`Shifts.small`](../AlgorithmAnalysis/Advanced/Shifts.lean#L51)<br>[`Shifts.once`](../AlgorithmAnalysis/Advanced/Shifts.lean#L79)<br>[`Shifts.average`](../AlgorithmAnalysis/Advanced/Shifts.lean#L96)<br>[`Shifts.candidates`](../AlgorithmAnalysis/Advanced/Shifts.lean#L122)<br>[`Shifts.local_best`](../AlgorithmAnalysis/Advanced/Shifts.lean#L131)<br>[`Shifts.fixed`](../AlgorithmAnalysis/Advanced/Shifts.lean#L147)<br>[`Shifts.approximation`](../AlgorithmAnalysis/Advanced/Shifts.lean#L196) |
| [Irrational Ford Fulkerson](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L139)<br>[`InfiniteFlow.send`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L67)<br>[`InfiniteFlow.bottle`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L73) | All arc flows converge on an eight-vertex network. The limit is feasible and has value below three while maximum flow is thirty. Every selected path pushes a positive bottleneck. | [`InfiniteFlow.irr`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L22)<br>[`InfiniteFlow.initial`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L119)<br>[`InfiniteFlow.invariant`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L179)<br>[`InfiniteFlow.bottleneck`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L161)<br>[`InfiniteFlow.legal`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L216)<br>[`InfiniteFlow.optimum_witness`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L106)<br>[`InfiniteFlow.optimum`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L111)<br>[`InfiniteFlow.suboptimal`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L244)<br>[`InfiniteFlow.core_limit`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L259)<br>[`InfiniteFlow.converge`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L287) |
| [Queued Kahn sorting](../AlgorithmAnalysis/Advanced/Indegree.lean#L164)<br>[`Indegree.release`](../AlgorithmAnalysis/Advanced/Indegree.lean#L32)<br>[`Indegree.inc`](../AlgorithmAnalysis/Advanced/Indegree.lean#L16)<br>[`Indegree.drain`](../AlgorithmAnalysis/Advanced/Indegree.lean#L83) | A zero count enqueues a source exactly once. The emitted order and blocked remainder meet the same specification as source scanning, including repeated arcs. | [`Indegree.counts`](../AlgorithmAnalysis/Advanced/Indegree.lean#L20)<br>[`Indegree.release_spec`](../AlgorithmAnalysis/Advanced/Indegree.lean#L40)<br>[`Indegree.zero`](../AlgorithmAnalysis/Advanced/Indegree.lean#L93)<br>[`Indegree.run`](../AlgorithmAnalysis/Advanced/Indegree.lean#L97)<br>[`Indegree.linear`](../AlgorithmAnalysis/Advanced/Indegree.lean#L171) |
| [Shortest residual augmentation](../AlgorithmAnalysis/Advanced/Augment.lean#L79)<br>[`Augment.increaseBy`](../AlgorithmAnalysis/Advanced/Augment.lean#L80)<br>[`Augment.applyPath`](../AlgorithmAnalysis/Advanced/Augment.lean#L26) | The predecessor path of the proved shortest flow program has minimum residual length. Its true bottleneck is attained, is positive and equals the increase in source divergence. | [`Augment.compute`](../AlgorithmAnalysis/Advanced/Augment.lean#L34)<br>[`Augment.shortest`](../AlgorithmAnalysis/Advanced/Augment.lean#L43)<br>[`Augment.path`](../AlgorithmAnalysis/Advanced/Augment.lean#L48)<br>[`Augment.minimum`](../AlgorithmAnalysis/Advanced/Augment.lean#L62)<br>[`Augment.augmentation`](../AlgorithmAnalysis/Advanced/Augment.lean#L82) |
| [Indexed Edmonds Karp](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L128)<br>[`SparseFlow.row`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L16)<br>[`SparseFlow.live`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L19)<br>[`SparseFlow.parent`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L22)<br>[`SparseFlow.pass`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L87)<br>[`SparseFlow.meter`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L109) | Loopless nonnegative integer capacities with both directions of each supported pair indexed, constant time label, capacity and reverse access. The adaptive bound also uses the cut value and initial potential. Input conversion is excluded. | [`SparseFlow.supported`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L25)<br>[`SparseFlow.live_eq`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L36)<br>[`SparseFlow.parent_eq`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L47)<br>[`SparseFlow.entries`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L58)<br>[`SparseFlow.arcs_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L71)<br>[`SparseFlow.pass_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L92)<br>[`SparseFlow.meter_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L113)<br>[`SparseFlow.adaptive`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L132)<br>[`SparseFlow.active_bound`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L148) |
| [Exact alias sampling](../AlgorithmAnalysis/Advanced/Alias.lean#L221)<br>[`Alias.partition`](../AlgorithmAnalysis/Advanced/Alias.lean#L154)<br>[`Alias.fill`](../AlgorithmAnalysis/Advanced/Alias.lean#L88)<br>[`Alias.build`](../AlgorithmAnalysis/Advanced/Alias.lean#L190)<br>[`Alias.pick`](../AlgorithmAnalysis/Advanced/Alias.lean#L27)<br>[`Alias.draw`](../AlgorithmAnalysis/Advanced/Alias.lean#L205)<br>[`Alias.work`](../AlgorithmAnalysis/Advanced/Alias.lean#L235) | Nonnegative integer weights of positive total B, repeated labels allowed. One uniform column and one independent threshold in [0,B) give one table access and one comparison per sample. Drawing random bits and integer bit complexity are separate. | [`Alias.split_hits`](../AlgorithmAnalysis/Advanced/Alias.lean#L32)<br>[`Alias.fill_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L98)<br>[`Alias.partition_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L160)<br>[`Alias.scale_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L181)<br>[`Alias.exact_mass`](../AlgorithmAnalysis/Advanced/Alias.lean#L194)<br>[`Alias.lookup`](../AlgorithmAnalysis/Advanced/Alias.lean#L207)<br>[`Alias.distribution`](../AlgorithmAnalysis/Advanced/Alias.lean#L225)<br>[`Alias.linear`](../AlgorithmAnalysis/Advanced/Alias.lean#L238) |
| [Uniform Quickselect tails](../AlgorithmAnalysis/Advanced/QuickTail.lean#L19)<br>[`QuickTail.child`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L14)<br>[`QuickTail.tail`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L131) | For every integer C at least zero and n at least 4j with j=3C+1, the median takes more than Cn comparisons with probability at least (4j) to the power −j. This positive lower limit is uniform in n. Convergence to an exact limiting law is separate. | [`QuickTail.next`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L26)<br>[`QuickTail.shrink`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L39)<br>[`QuickTail.expected`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L64)<br>[`QuickTail.floor_law`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L84)<br>[`QuickTail.streak`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L97)<br>[`QuickTail.median`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L135) |
| [Indexed binary clauses](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L130)<br>[`ImplicationIndex.load`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L14)<br>[`ImplicationIndex.keys`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L108)<br>[`ImplicationIndex.charge`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L193) | Load both graph orientations from clauses with duplicates and stamp the reverse finishing order once. Return a satisfying assignment or a literal in the same component as its complement. | [`ImplicationIndex.entries`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L18)<br>[`ImplicationIndex.size`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L28)<br>[`ImplicationIndex.two`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L47)<br>[`ImplicationIndex.mem`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L52)<br>[`ImplicationIndex.paths`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L80)<br>[`ImplicationIndex.index`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L96)<br>[`ImplicationIndex.keys_eq`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L116)<br>[`ImplicationIndex.answer`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L148)<br>[`ImplicationIndex.linear`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L201) |
| [Doubling a metric spanning tree](../AlgorithmAnalysis/Advanced/MetricTours.lean#L190)<br>[`MetricTours.detour`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L132)<br>[`MetricTours.doubled`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L165)<br>[`MetricTours.shortcut`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L119) | Given a minimum tree in growth order, splice one out-and-back detour per edge. The resulting closed walk uses twice the number of tree edges. Shortcutting yields a tour costing at most twice any competing tour. | [`MetricTours.tree_bound`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L63)<br>[`MetricTours.first`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L83)<br>[`MetricTours.last`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L90)<br>[`MetricTours.cut`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L97)<br>[`MetricTours.shorten`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L121)<br>[`MetricTours.splice`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L139)<br>[`MetricTours.circuit`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L169)<br>[`MetricTours.twice`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L192) |
| [Christofides tour guarantee](../AlgorithmAnalysis/Advanced/MetricTours.lean#L119)<br>[`MetricTours.odd`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L203)<br>[`MetricTours.pairs`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L210)<br>[`MetricTours.MinimumMatching`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L207)<br>[`MetricTours.Circuit`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L280) | For any minimum spanning tree, minimum weight perfect matching on its odd vertices and Euler circuit certificate for the combined multigraph, the resulting tour costs at most three halves of any competing tour. Matching and circuit construction time are separate. | [`MetricTours.cycle_cut`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L107)<br>[`MetricTours.degree_sum`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L215)<br>[`MetricTours.exact_pairs`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L221)<br>[`MetricTours.alternating`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L230)<br>[`MetricTours.matching_bound`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L242)<br>[`MetricTours.half`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L263)<br>[`MetricTours.weight`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L285)<br>[`MetricTours.christofides`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L301) |
| [Klee Minty simplex path](../AlgorithmAnalysis/Advanced/PivotCube.lean#L199)<br>[`PivotCube.value`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L18)<br>[`PivotCube.pick`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L77)<br>[`PivotCube.left`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L84)<br>[`PivotCube.trace`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L165) | Triangular rational dictionaries with powers of five on the right. Dantzig selects a largest positive reduced coefficient. The walk from the all-zero basis has distinct vertices, ends with no improving edge and takes one fewer pivot than vertices. | [`PivotCube.box`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L24)<br>[`PivotCube.positive`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L32)<br>[`PivotCube.moved`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L45)<br>[`PivotCube.segment`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L58)<br>[`PivotCube.complement`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L88)<br>[`PivotCube.terminal`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L98)<br>[`PivotCube.dantzig`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L116)<br>[`PivotCube.gain`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L158)<br>[`PivotCube.run`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L172)<br>[`PivotCube.exponential`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L201) |
