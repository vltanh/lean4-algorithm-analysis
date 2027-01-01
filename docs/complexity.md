# Complexity results by problem

Compare bounds in the same unit. The source column links to the algorithm and any separate procedure that records its cost. In that case, the Lean result relates the measured output to the algorithm. Read the [specifications](algorithms.md) for input representations and the [guide](results.md) for proof ideas.

**Example.** On a graph with parallel arcs, DFS counts pops for every stored outgoing entry of a reached vertex. Kosaraju visits all vertices and its transpose stores only distinct arcs. The cost of constructing that transpose is outside the DFS count.

[Reading the bounds](#reading-the-bounds) · [Notation](#notation) · [Using a bound in Lean](analysis.md)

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
  * [Ordered shortest paths](#ordered-shortest-paths)
  * [Monotone matrix search](#monotone-matrix-search)
  * [Packed difference tables](#packed-difference-tables)
  * [Heap maintenance](#heap-maintenance)
  * [Resampling](#resampling)
  * [Weighted matching](#weighted-matching)
  * [Primal dual network design](#primal-dual-network-design)
  * [Lowlinks](#lowlinks)
  * [Unit networks](#unit-networks)
  * [Sequential splaying](#sequential-splaying)
  * [Static range minima](#static-range-minima)
  * [Integer predecessors](#integer-predecessors)
  * [Succinct indexes](#succinct-indexes)
  * [Difference covers](#difference-covers)
  * [Undirected lowlinks](#undirected-lowlinks)
  * [Euler tour forests](#euler-tour-forests)
  * [Nearest pairs](#nearest-pairs)
  * [Sampled spanning forests](#sampled-spanning-forests)
  * [Segment events](#segment-events)
  * [Incremental triangulation](#incremental-triangulation)
  * [Supporting lines](#supporting-lines)
  * [Strong probable prime testing](#strong-probable-prime-testing)
  * [Balanced allocations](#balanced-allocations)
  * [High load hashing](#high-load-hashing)
  * [General matching](#general-matching)
  * [Preferred paths](#preferred-paths)
  * [Negative lengths](#negative-lengths)
  * [Geodesics in a sleeve](#geodesics-in-a-sleeve)
  * [Standard two pass pairing heaps](#standard-two-pass-pairing-heaps)

## Reading the bounds

* **Exact** gives the charge on every specified input. **Upper bound** allows smaller charges. **Sharp maximum** includes an attaining input under the stated conditions. **Amortized** includes the change in potential.
* **Minimum** counts the smallest sufficient family of tests. A repair bound counts restored edges. These quantities measure the output.
* **† Checked** proves a statement about a certificate or a wrapper. A fallback may run a different algorithm.
* **‡ Upstream** links the RAM program to a [pinned graph proof](verification.md) for loopless undirected multigraphs with at least two vertices.

### Notation

* $n$ counts vertices or input entries, $m$ counts edges, $s$ counts starts including repetitions, $M$ counts stored arcs and $D$ counts distinct directed arcs. $M_R$ counts stored arcs leaving reached vertices. For a matrix, count only present arcs in $M$. For flow, $A$ counts [eligible oriented pairs](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L15), excluding loops, pairs entering the source and pairs leaving the sink.
* $L(n)=\lceil\log_2 n\rceil$ and $\ell(n)=\lfloor\log_2 n\rfloor$, both zero at zero. $T(n)=nL(n)+1-2^{L(n)}$ is the mergesort comparison budget. Subtraction of natural numbers stops at zero.
* The [permutation budget](../AlgorithmAnalysis/Core/Permute.lean#L84) satisfies $P(0)=1$ and $P(j+1)=(j+1)(1+P(j))$. The [assignment budget](../AlgorithmAnalysis/Core/Assign.lean#L24) satisfies $B(m,0)=1$ and $B(m,j+1)=m(1+B(m,j))$.
* For price optimization, $V$ is the number of points in the box and $H(k,V)$ is the [partition bound](../AlgorithmAnalysis/Profile/Optimization/SearchBound.lean#L176), the smaller of $B(k,V)$ and $1+k\sum_{i=0}^{V-1} p_k(i)$, where $p_k(i)$ counts set partitions into at most $k$ blocks.
* For a finite system, $C(r)$ counts the [candidates in the first $r$ rounds](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L224). Each round charges the exits and one candidate per arc and point on its destination frontier in the preceding round.

## Graph algorithms

### Traversal and reachability

[Specifications and assumptions](algorithms.md#traversal-and-reachability)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Depth-first search (DFS)](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L202)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Exact | $s+M_R$ | Stack pops, including repeated starts. | [`Bounds.stack_exact`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L48) |
| [Breadth-first search (BFS)](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L203)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Upper bound | $s+2M_R$ | Queue pops and level changes for $s$ starts. | [`Bounds.traverse_reached`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L35)<br>[`Bounds.traverse_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L42) |
| [0–1 BFS](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L37)<br>[`Bounds.traverse`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L18) | Upper bound | $s+2M_R$ | Pops and level changes on zero and unit arcs. | [`Bounds.traverse_reached`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L35)<br>[`Bounds.traverse_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L42) |
| [Indexed reachability](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L47) | Upper bound | $1+M$ | Pops for a query on existing rows. | [`Bounds.Represents.query_spec`](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L50) |
| [Reachability from an edge list](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L86)<br>[`EdgeList.rows`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L33)<br>[`EdgeList.table`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L27) | Upper bound | $1+m$ | Pops per query. Row construction costs exactly $m$ insertions separately. | [`EdgeList.reachable_spec`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L89)<br>[`EdgeList.table_cost`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L35) |
| [Batch reachability](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L96) | Upper bound | $m+q(1+m)$ | Exactly $m$ insertions plus the pops for $q$ queries. | [`EdgeList.batch_spec`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L110) |
| [Transitive closure](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)<br>[`Search.traversals`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L21) | Sharp maximum | $n(1+M)$ | Pops across all roots. Equality for empty rows throughout or strong connectivity. | [`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30)<br>[`Search.closure_work_eq_iff`](../AlgorithmAnalysis/Graphs/Traversal/Coverage.lean#L91) |

### Unweighted routes and metrics

[Specifications and assumptions](algorithms.md#unweighted-routes-and-metrics)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Shortest path by reverse BFS](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L42) | Upper bound | $1+2D,\ M$ | Reverse queue events and forward inspections, respectively. Excludes transpose construction. | [`Routes.shortest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L193) |
| [Shortest path membership](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L346)<br>[`Routes.measuredThrough`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L482) | Upper bound | $2+2(M+D)$ | Queue events in both searches. Excludes transpose construction and final filtering. | [`Routes.measuredThrough_spec`](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L486) |
| [Eccentricity](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L113)<br>[`Search.eccentricities`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L191) | Upper bound | $n(1+2M)$ | Queue events for all sources. One row costs at most $1+2M$. Excludes maxima. | [`Search.eccentricities_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L194)<br>[`Search.distanceRow_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L185) |
| [Radius](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L117)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Upper bound | $n(1+2M)$ | Queue events in the shared computation of radius, diameter and center. Excludes aggregation. | [`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |
| [Diameter](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L116)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Upper bound | $n(1+2M)$ | Queue events in the shared computation of radius, diameter and center. Excludes aggregation. | [`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |
| [Center](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L121)<br>[`Search.metrics`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L202) | Upper bound | $n(1+2M)$ | Queue events in the shared computation of radius, diameter and center. Excludes aggregation. | [`Search.metrics_spec`](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L207) |

### Dependencies and directed cycles

[Specifications and assumptions](algorithms.md#dependencies-and-directed-cycles)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Cycle detection by reachability](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L18)<br>[`Search.measuredCycle`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L25) | Upper bound | $M(1+M)$ | Stack pops in return-path tests. Stops at the first returning arc. | [`Search.measuredCycle_spec`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L29) |
| [Kahn topological sort](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82)<br>[`Search.Kahn.measured`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L55) | Sharp maximum | $n(n+1)/2$ | Source tests in the list implementation. Each test can scan adjacency lists. | [`Search.Kahn.measured_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L58)<br>[`Search.Kahn.measured_sharp`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L92) |
| [DFS topological sort](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L37) | Exact | $2n+M$ | Visit and finish requests in the underlying DFS forest. A topological order requires a DAG. | [`Postorder.forest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L433) |
| [Transitive reduction](../AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L20)<br>[`Search.closure`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22) | Upper bound | $n(1+M)$ | Stack pops to build the closure table. Excludes checks for intermediate vertices. | [`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30) |

### Components and separators

[Specifications and assumptions](algorithms.md#components-and-separators)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Connected components](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L34) | Exact | $2n+M$ | Visit and finish requests for a permutation of roots. Component interpretation assumes symmetry. | [`Postorder.forest_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L433) |
| [Kosaraju SCC](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469) | Exact | $4n+M+D$ | DFS requests in both passes. Excludes transpose construction. | [`Postorder.kosaraju_spec`](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L506) |
| [Tarjan SCC](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L79)†<br>[`Search.checkedSCC`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L111) | Checked | n/a | Certificate or wrapper | [`Search.scc_verified`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L115) |
| [Component ranks](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L19) | Exact | $4n+M+D$ | DFS requests for both forests. Excludes transpose construction and rank lookup. | [`Postorder.ranks_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L47) |
| [Predecessor set ranks](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L64)<br>[`Search.closure`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)<br>[`Search.sorted`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L100) | Upper bound | $n(1+M)$ | Stack pops in the closure stage. Excludes predecessor set construction and ranking. | [`Search.closure_work`](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L30) |
| [Bridges and articulation points by deletion](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L32)<br>[`Lowlink.byDeletion`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L51) | Exact | $m+n^2+n^3$ | Reachability queries for edge endpoints and shared pair tables. Excludes the work inside each query and subsequent lookups. | [`Lowlink.byDeletion_exact`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L61) |
| [Lowlink bridges, cut vertices and blocks](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L77)† | Checked | n/a | Certificate or wrapper | [`Lowlink.correct`](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L44) |

### Vertex peeling

[Specifications and assumptions](algorithms.md#vertex-peeling)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [k-core](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L64)<br>[`Search.Core.measured`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L129) | Upper bound | $n(n+1)/2$ | Degree tests across simultaneous pruning rounds. Excludes neighbor enumeration. | [`Search.Core.measured_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L131) |
| [Core numbers](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L79)<br>[`Search.Core.numbers`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L137) | Upper bound | $n(n+1)^2/2$ | Degree tests over thresholds from zero through $n$. Excludes neighbor enumeration and lookups. | [`Search.Core.numbers_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L141) |
| [Degeneracy](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L103)<br>[`Search.Core.numbers`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L137) | Upper bound | $n(n+1)^2/2$ | Degree tests for the shared core layers. Excludes neighbor enumeration and maxima. | [`Search.Core.degeneracy_spec`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L150) |

### Functional graphs and rooted trees

[Specifications and assumptions](algorithms.md#functional-graphs-and-rooted-trees)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Floyd cycle finding](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L232) | Sharp maximum | $\max(4n,5n-4)$ | Successor calls on a finite domain of size $n>0$. | [`Cycle.floyd_spec`](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L253)<br>[`Cycle.floyd_sharp`](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L313) |
| [Binary lifting](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L22) | Exact | $nh$ | Table entries for $h$ levels. | [`Lifting.build_spec`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L66) |
| [Ancestor queries](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L27) | Exact | $h$ | Bit tests. Distances are taken modulo $2^h$. | [`Lifting.jump_mod`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L107) |
| [Lowest common ancestor (LCA)](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L48) | Exact | $2h\ \text{or}\ 3h+1$ | Tests and final parent step on a rooted tree with query depths below $2^h$. The shorter case applies when depth alignment suffices. | [`Lifting.lca_exact`](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L228) |

### Single source and multisource paths

[Specifications and assumptions](algorithms.md#single-source-and-multisource-paths)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Dijkstra with a hollow heap](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19) | Upper bound | $303M+265n+92n\ell(n)+39$ | Real RAM instructions from flat nonnegative arcs, including loading. | [`Dijkstra.verified`](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L106) |
| [Dijkstra with seed costs](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Dual.lean#L11) | Upper bound | $293M+251n+92n\ell(n)+24$ | Real RAM instructions on represented lists with nonnegative lengths and finite seed costs. | [`Dijkstra.seeded`](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Distances.lean#L165) |
| [Dijkstra with a target](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25) | Upper bound | $n(n-1)/2+M$ | Minimum comparisons and attempted relaxations for nonnegative weights. | [`Setting.dijkstra_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L94) |
| [A* search](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25) | Upper bound | $n(n-1)/2+M$ | Minimum comparisons and attempted relaxations with a consistent heuristic. | [`Setting.astar_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L76) |
| [Bellman–Ford](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110)<br>[`Bounds.signed`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L121)<br>[`Closure.signedRow`](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean#L356)<br>[`Total.bellmanFord`](../AlgorithmAnalysis/Graphs/Checked.lean#L166) | Exact | $nM$ | Relaxation attempts in the signed passes. Excludes propagation. | [`Bounds.signed_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L124) |
| [Priced Bellman–Ford](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L81) | Upper bound | $anM+b(n+M)$ | Price $a$ per relaxation attempt and $b$ per propagation pop. | [`Bounds.pricedSigned_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L113) |
| [DAG shortest paths](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L73)<br>[`Bounds.pass`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L18) | Exact | $M$ | Relaxation attempts given a topological order. | [`Bounds.dag_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L48) |
| [DAG longest paths](../AlgorithmAnalysis/Graphs/Paths/DAG.lean#L118)<br>[`Bounds.longestPass`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L56) | Exact | $M$ | Relaxation attempts with negated weights given a topological order. | [`Bounds.longestPass_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L62) |
| [Checking a shortest-path row](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L25)<br>[`Bounds.checkRow`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L30)<br>[`Closure.certify`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L87) | Upper bound | $1+M$ | Stack pops in the tight-arc search. Excludes edge inequalities and fallback. | [`Bounds.checkRow_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L37) |

### All pairs and reweighting

[Specifications and assumptions](algorithms.md#all-pairs-and-reweighting)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Floyd–Warshall closure](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L83)<br>[`Closure.measuredFloyd`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L206) | Exact | $n^3$ | Pivot cell updates. Excludes initialization and final classification. | [`Closure.measuredFloyd_exact`](../AlgorithmAnalysis/Graphs/Paths/Closure.lean#L210) |
| [Floyd matrix machine](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112) | Exact | $11n^3+10n^2+9n+4$ | Matrix machine instructions on a signed input. | [`MatrixRAM.verified`](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L156) |
| [Johnson potentials](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L118)<br>[`AllPairs.prepare`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L26) | Exact | $(n-1)M$ | Relaxation attempts from zero seed costs. Feasibility checking costs $M$ further visits. | [`AllPairs.prepare_exact`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L47)<br>[`AllPairs.check_exact`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L69) |
| [Johnson all-pairs paths](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L41) | Exact | $(n-1)M+M+S$ | Potential relaxations, feasibility visits and searches. $S=0$ on rejection, otherwise $S=n(n(n-1)/2+M)$. | [`AllPairs.johnson_spec`](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L115) |
| [Johnson with ordered sets](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L150)†<br>[`Closure.apsp`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L152) | Checked | n/a | Certificate or wrapper | [`Closure.sound`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L36) |

### Bottlenecks and propagation

[Specifications and assumptions](algorithms.md#bottlenecks-and-propagation)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Widest paths](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L41)<br>[`Bottleneck.measuredWidest`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L144) | Upper bound | $M(1+M)$ | Stack pops across threshold searches with repeated weights. Excludes weight enumeration and row construction. | [`Bottleneck.measuredWidest_spec`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L149) |
| [Minimax paths](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L46)<br>[`Bottleneck.measuredMinimax`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L163) | Upper bound | $M(1+M)$ | Stack pops across threshold searches with repeated weights. Excludes weight enumeration and row construction. | [`Bottleneck.measuredMinimax_spec`](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L168) |
| [Minimax label setting](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L127) | Upper bound | $n(n-1)/2+M$ | Minimum comparisons and bottleneck relaxations. | [`Setting.bottleneck_spec`](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L161) |
| [Maximum seed propagation](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18) | Upper bound | $293M+251n+92n\ell(n)+24$ | Real RAM instructions on represented lists. | [`Propagation.verified`](../AlgorithmAnalysis/Graphs/Paths/Propagation.lean#L84) |

### Spanning trees and forests

[Specifications and assumptions](algorithms.md#spanning-trees-and-forests)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Prim](../AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18) | Upper bound | $293M+250n+92n\ell(n)+24$ | Real RAM instructions for a maximum forest on symmetric lists. | [`Prim.prim_runs`](../AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L215) |
| [Kruskal](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L130)<br>[`Forest.measuredKruskal`](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L204) | Exact | $m+nk$ | Edge decisions plus label entries written for $k$ accepted edges. Excludes sorting. | [`Forest.measuredKruskal_exact`](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L206) |
| [Kruskal with union by size](../AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28) | Upper bound | $mL(m)+1-2^{L(m)},\ 2m(1+\ell(n))$ | Key comparisons (first bound) and parent reads (second) for union by size. | [`SortedForest.kruskal_spec`](../AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L84) |
| [Borůvka](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L71)† | Checked | n/a | Certificate or wrapper | [`Forest.optimal`](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L47) |

### Global cuts and connectivity

[Specifications and assumptions](algorithms.md#global-cuts-and-connectivity)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Stoer–Wagner](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13) | Upper bound | $3n+4+(n-1)(299M+265n+92n\ell(n)+37)$ | Real RAM instructions on symmetric nonnegative capacities, $n\ge 2$. | [`SW.verified`](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L92) |
| [CAPFOREST](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L365)‡ | Order bound | $O(m+n\ell(n))$ | Real RAM instructions with positive capacities. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L155) |
| [Nagamochi–Ibaraki min cut](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L369)‡ | Order bound | $O(m+pn+n^2\ell(n))$ | Real RAM instructions with positive capacities and $p$ distinct unordered endpoint pairs. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L293) |
| [Edge connectivity by contraction](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L334)‡ | Order bound | $O(1+mn)$ | Real RAM instructions for unweighted edges. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L38) |
| [Edge connectivity by doubling](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L354)‡ | Order bound | $O(1+m+\lambda n^2)$ | Real RAM instructions for edge connectivity $\lambda$. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Doubling.lean#L146) |
| [Hybrid edge connectivity](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L382)‡ | Order bound | $O(1+m+\min(\lambda n^2,pn+n^2\ell(n)))$ | Real RAM instructions for edge connectivity $\lambda$ and $p$ distinct unordered endpoint pairs. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Fast.lean#L146) |
| [Threshold connectivity](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L347)‡ | Order bound | $O(m+kn^2)$ | Real RAM instructions for threshold $k>0$. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Doubling.lean#L34) |

### Sparse cut certificates

[Specifications and assumptions](algorithms.md#sparse-cut-certificates)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Sparse subgraph construction](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L338)‡ | Order bound | $O(n+m)$ | Real RAM instructions to mark the requested prefix. | [Graph proof](https://github.com/formal-network-science/lean4-nagamochi1992/blob/8b0d817a1ef2a510cde1fa489c44a80cf36e13da/Nagamochi1992/Programs/Results.lean#L133) |
| [Simple graph prefix repair](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L22) | Sharp maximum | $n-k-2\ \text{or}\ n-k-1$ | Minimum restored edges for a simple graph with edge connectivity $\lambda$. Use the first expression if $\lambda\le k$ and the second otherwise. Subtraction stops at zero. | [`Repair.sharp`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L309)<br>[`Repair.upper`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L195) |
| [Multigraph prefix repair](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L21) | Sharp maximum | $n-2\ \text{or}\ n-1$ | Minimum restored edge identities in a multigraph of edge connectivity $\lambda$. Use the first expression if $\lambda\le k$ and the second otherwise. | [`Multi.sharp`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L195)<br>[`Multi.upper`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L100) |

### Maximum flow and terminal cuts

[Specifications and assumptions](algorithms.md#maximum-flow-and-terminal-cuts)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Edmonds–Karp](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122) | Upper bound | $\min(F,A\lceil n/2\rceil)$ | Successful augmentations with flow value $F$. $A$ counts eligible oriented pairs. Excludes path searches. | [`Flow.edmonds_karp`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L124)<br>[`Flow.budget_le`](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L120) |
| [Layered shortest augmentation](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L129)† | Checked | n/a | Certificate or wrapper | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83) |
| [Dinic](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L130)† | Checked | n/a | Certificate or wrapper | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83) |
| [Push–relabel](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L133)† | Checked | n/a | Certificate or wrapper | [`Flow.verified`](../AlgorithmAnalysis/Graphs/Flow/Residual.lean#L83) |
| [Gomory–Hu pair queries](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L21)†<br>[`Flow.query`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L84)<br>[`Flow.certified`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L95) | Checked | n/a | Certificate or wrapper | [`Flow.chain_bound`](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L62) |

### Matching and assignment

[Specifications and assumptions](algorithms.md#matching-and-assignment)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Greedy maximal matching](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L29)<br>[`Matching.measuredGreedy`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L137) | Exact | $n^2$ | Ordered pair decisions including loops. Excludes set operations. | [`Matching.measuredGreedy_exact`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L141) |
| [Endpoint vertex cover](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L33)<br>[`Matching.measuredGreedy`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L137) | Exact | $n^2$ | Ordered pair decisions for the matching and its endpoint set together. | [`Matching.measuredGreedy_exact`](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L141) |
| [Bipartite matching and minimum cover](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L59) | Exact | $q$ | Successful unit augmentations for maximum matching size $q$. | [`Bipartite.solve_exact`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L321) |
| [Hall assignment](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L459)<br>[`Bipartite.assignment`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L427) | Exact | $q$ | Successful augmentations inside the matching solver, where $q$ is the optimum size. Excludes witness extraction. | [`Bipartite.solve_exact`](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L321) |
| [Hopcroft–Karp](../AlgorithmAnalysis/Graphs/Matching/Augment.lean#L110)† | Checked | n/a | Certificate or wrapper | [`Matching.verified`](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean#L83) |
| [Edmonds blossom](../AlgorithmAnalysis/Graphs/Matching/Augment.lean#L82)† | Checked | n/a | Certificate or wrapper | [`Matching.verified`](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean#L83) |
| [Hungarian assignment](../AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L44)† | Checked | n/a | Certificate or wrapper | [`Assignment.verified`](../AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L35) |

### Trails and tours

[Specifications and assumptions](algorithms.md#trails-and-tours)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Hierholzer Euler trail](../AlgorithmAnalysis/Graphs/Tours/Euler.lean#L32) | Upper bound | $2m+1$ | Outgoing arc requests, exact on success. Excludes list search and validation. | [`Tours.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Euler.lean#L294) |
| [Hamiltonian path](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22) | Upper bound | $P(n-1)$ | Extension and terminal tests after fixing the start. | [`Hamilton.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L53)<br>[`Permute.budget_slack`](../AlgorithmAnalysis/Core/Permute.lean#L213) |
| [Hamiltonian cycle](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22) | Sharp maximum | $P(n-1)$ | Extension and terminal tests with a final edge to the start. | [`Hamilton.solve_spec`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L53)<br>[`Hamilton.sharp`](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L74) |

### Coloring and independent sets

[Specifications and assumptions](algorithms.md#coloring-and-independent-sets)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Bipartite coloring](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L157)<br>[`Search.paint`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L132) | Exact | $8n+M'+D'$ | DFS requests. Primes refer to the doubled parity graph. Excludes construction and transposition. | [`Postorder.twoColor_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L163) |
| [First-fit coloring](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L49)<br>[`Coloring.measuredFirstFit`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L133) | Exact | $n^2$ | Neighbor tests. Excludes set operations and choosing a free color. | [`Coloring.measuredFirstFit_exact`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L135) |
| [Exact k-coloring](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L32) | Upper bound | $B(k,n)$ | Assignment and final tests for $k$ colors on $n$ vertices. | [`Coloring.color_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L34) |
| [Chromatic number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L52) | Upper bound | $L(n+1),\ L(n+1)B(n,n)$ | Colorability calls and assignment tests, respectively. | [`Coloring.chromatic_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L54) |
| [Maximal independent set](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L51)<br>[`Coloring.measuredFirstFit`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L133) | Exact | $n^2$ | Neighbor tests in first-fit. Extracting the zero class adds no such tests. | [`Coloring.measuredIndependent_exact`](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L139) |
| [Independence number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L141) | Upper bound | $L(n+1),\ L(n+1)B(n,n)$ | Clique calls on the complement and assignment tests, respectively. | [`Clique.number_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L119) |
| [Minimum vertex cover size](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L142) | Upper bound | $L(n+1),\ L(n+1)B(n,n)$ | Clique calls on the complement and assignment tests, respectively. | [`Clique.vertexCover_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L171) |

### Cliques and embeddings

[Specifications and assumptions](algorithms.md#cliques-and-embeddings)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Clique search](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L78) | Upper bound | $B(n,k)$ | Assignment and final tests for a clique of size $k$. | [`Clique.find_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L80) |
| [Clique number](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L117) | Upper bound | $L(n+1),\ L(n+1)B(n,n)$ | Clique calls and assignment tests, respectively. | [`Clique.number_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L119) |
| [Subgraph embedding](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205) | Upper bound | $B(m,n)$ | Assignment and final tests for $n$ pattern vertices and $m$ host vertices. | [`Embedding.embed_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L208) |
| [Graph isomorphism](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205) | Upper bound | $B(n,n)$ | Assignment and final tests for graphs of equal order. | [`Embedding.isomorphism`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L226) |

### Implications and satisfiability

[Specifications and assumptions](algorithms.md#implications-and-satisfiability)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [2-SAT](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L105)<br>[`Postorder.model`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L70)<br>[`Search.valuation`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L94) | Exact | $8n+M'+D'$ | DFS requests for $n$ variables. Primes refer to the implication graph. Excludes construction and transposition. | [`Postorder.sat_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L108) |
| [Checking an implication model](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L32)†<br>[`Total.clauses`](../AlgorithmAnalysis/Graphs/Checked.lean#L61) | Checked | n/a | Certificate or wrapper | [`Search.conflict`](../AlgorithmAnalysis/Graphs/Constraints/Models.lean#L22) |
| [Implication closure](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L197)<br>[`Search.implication`](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean#L39) | Exact | $s+M_R$ | Propagation pops from $s$ assumptions, including repeats. | [`Postorder.consequences_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L202) |
| [Nearest satisfying model](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L275) | Exact | $s+M_R$ | Propagation pops with a valid initial model and paired implications. Excludes valuation lookup. | [`Postorder.extendModel_spec`](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L325) |

## Search and ordering

### Finding a boundary

[Specifications and assumptions](algorithms.md#finding-a-boundary)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Linear search](../AlgorithmAnalysis/Core/Threshold.lean#L23) | Exact | $\min(n,a+1)$ | Probes for first true offset $a$ from the start, with $a=n$ on failure. | [`Boundary.linear_spec`](../AlgorithmAnalysis/Core/Threshold.lean#L48) |
| [Binary search](../AlgorithmAnalysis/Core/Threshold.lean#L37) | Sharp maximum | $L(n+1)$ | Probes of a monotone predicate in a range of length $n$. | [`Boundary.binary_spec`](../AlgorithmAnalysis/Core/Threshold.lean#L77)<br>[`Boundary.sharp`](../AlgorithmAnalysis/Core/Threshold.lean#L108)<br>[`Boundary.optimal`](../AlgorithmAnalysis/Core/Threshold.lean#L189) |
| [Exponential search](../AlgorithmAnalysis/Sequences/Boundary.lean#L21) | Upper bound | $2L(a+1)+1$ | Probes for a monotone predicate with first true index $a$, or $a=n$ on failure. | [`Boundary.exponential_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L70) |
| [Lower bound](../AlgorithmAnalysis/Sequences/Boundary.lean#L83) | Upper bound | $L(n+1)$ | Probes of a sorted vector. | [`Boundary.lower_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L112) |
| [Upper bound](../AlgorithmAnalysis/Sequences/Boundary.lean#L86) | Upper bound | $L(n+1)$ | Probes of a sorted vector. | [`Boundary.upper_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L120) |
| [Equal range](../AlgorithmAnalysis/Sequences/Boundary.lean#L128) | Upper bound | $2L(n+1)$ | Probes for both endpoints of a block in a sorted vector. | [`Boundary.locate_spec`](../AlgorithmAnalysis/Sequences/Boundary.lean#L131) |

### Batch frequencies

[Specifications and assumptions](algorithms.md#batch-frequencies)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Repeated scans](../AlgorithmAnalysis/Sequences/Frequency.lean#L35)<br>[`Frequency.scan`](../AlgorithmAnalysis/Sequences/Frequency.lean#L20) | Exact | $qn$ | Key comparisons for $q$ queries. | [`Frequency.linear_exact`](../AlgorithmAnalysis/Sequences/Frequency.lean#L38) |
| [Sort and search](../AlgorithmAnalysis/Sequences/Frequency.lean#L83)<br>[`Frequency.query`](../AlgorithmAnalysis/Sequences/Frequency.lean#L65) | Upper bound | $T(n)+2qL(n+1)$ | Comparisons for mergesort and $q$ range searches. | [`Frequency.indexed_spec`](../AlgorithmAnalysis/Sequences/Frequency.lean#L88) |
| [Choosing a frequency strategy](../AlgorithmAnalysis/Sequences/Frequency.lean#L108) | Upper bound | $\min(qn,T(n)+2qL(n+1))$ | Key comparisons for the chosen strategy on $q$ queries. | [`Frequency.adaptive_spec`](../AlgorithmAnalysis/Sequences/Frequency.lean#L112) |

### Sorting by comparison

[Specifications and assumptions](algorithms.md#sorting-by-comparison)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Insertion sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L27) | Sharp maximum | $n(n-1)/2$ | Key comparisons. Strictly decreasing input attains the bound. | [`Ordering.insertion_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L117)<br>[`Ordering.insertion_decreasing`](../AlgorithmAnalysis/Sequences/Ordering.lean#L283) |
| [Selection sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L502) | Exact | $n(n-1)/2$ | Key comparisons across all passes. | [`Ordering.selectionSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L505) |
| [Bubble sort](../AlgorithmAnalysis/Sequences/Ordering.lean#L503) | Exact | $n(n-1)/2$ | Key comparisons across all passes. | [`Ordering.bubbleSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L509) |
| [Mergesort](../AlgorithmAnalysis/Sequences/Ordering.lean#L43)<br>[`Ordering.merge`](../AlgorithmAnalysis/Sequences/Ordering.lean#L31) | Upper bound | $T(n)$ | Key comparisons across merges. | [`Ordering.mergeSort_comparisons`](../AlgorithmAnalysis/Sequences/Ordering.lean#L378) |
| [Quicksort](../AlgorithmAnalysis/Sequences/Ordering.lean#L78)<br>[`Ordering.partition`](../AlgorithmAnalysis/Sequences/Ordering.lean#L45) | Sharp maximum | $n(n-1)/2$ | Key comparisons with the first pivot. Nondecreasing input attains the bound. | [`Ordering.quickSort_spec`](../AlgorithmAnalysis/Sequences/Ordering.lean#L201)<br>[`Ordering.quickSort_increasing`](../AlgorithmAnalysis/Sequences/Ordering.lean#L305) |
| [Leftist heapsort](../AlgorithmAnalysis/Sequences/HeapSort.lean#L13)<br>[`Leftist.Heap.load`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L57)<br>[`Leftist.Heap.drain`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L59) | Upper bound | $3n\ell(n+1)$ | Key comparisons to build and drain the heap. | [`Leftist.Heap.sort_bound`](../AlgorithmAnalysis/Sequences/HeapSort.lean#L15) |

### Sorting by digits

[Specifications and assumptions](algorithms.md#sorting-by-digits)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Stable bucket distribution](../AlgorithmAnalysis/Sequences/Radix.lean#L28) | Exact | $n+r$ | Insertions and visits to $r$ buckets. | [`Radix.distribute_spec`](../AlgorithmAnalysis/Sequences/Radix.lean#L112) |
| [LSD radix sort](../AlgorithmAnalysis/Sequences/Radix.lean#L244) | Exact | $i(n+r)$ | Insertions and bucket visits for $i$ digits in base $r>0$. | [`Radix.sort_spec`](../AlgorithmAnalysis/Sequences/Radix.lean#L266) |

### Selection and extrema

[Specifications and assumptions](algorithms.md#selection-and-extrema)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Quickselect](../AlgorithmAnalysis/Sequences/Selection.lean#L29) | Sharp maximum | $n(n-1)/2$ | Key comparisons over inputs and ranks. The last rank on sorted data attains the bound for $n>0$. | [`Ordering.selectK_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L42)<br>[`Ordering.selectK_sorted_cost`](../AlgorithmAnalysis/Sequences/Selection.lean#L82) |
| [Median](../AlgorithmAnalysis/Sequences/Selection.lean#L31) | Upper bound | $n(n-1)/2$ | Key comparisons in selection at rank $\lfloor n/2\rfloor$. | [`Ordering.selectK_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L42) |
| [Pairwise minimum and maximum](../AlgorithmAnalysis/Sequences/Selection.lean#L158) | Exact | $\lfloor 3(n-1)/2\rfloor$ | Key comparisons, zero for the empty list. | [`Ordering.extrema_spec`](../AlgorithmAnalysis/Sequences/Selection.lean#L204) |

## Sequences and strings

### Maximum subarray

[Specifications and assumptions](algorithms.md#maximum-subarray)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Kadane with an empty segment](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L66)<br>[`MaxSegment.scan`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L58) | Exact | $2n$ | Comparisons allowing the empty segment. | [`MaxSegment.kadane_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L81) |
| [Kadane with a required entry](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L139) | Exact | $2\max(0,n-1)$ | Comparisons when a nonempty answer is required. | [`MaxSegment.nonempty_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L143) |
| [Dynamic maximum subarray](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L252)<br>[`MaxSegment.build`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L248)<br>[`MaxSegment.replace`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L255)<br>[`MaxSegment.Block.join`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L185) | Upper bound | $4\max(0,2h-1)$ | Comparisons per query with $h=L(n)$. Build costs $n+4(2^h-1)$ and an in-range update costs $1+4h$. | [`MaxSegment.query_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L270)<br>[`MaxSegment.build_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L264)<br>[`MaxSegment.replace_spec`](../AlgorithmAnalysis/Sequences/MaxSegment.lean#L279) |

### Subsequences and alignments

[Specifications and assumptions](algorithms.md#subsequences-and-alignments)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Longest increasing subsequence length](../AlgorithmAnalysis/Sequences/Subsequence.lean#L33) | Sharp maximum | $\sum_{j=1}^{k}L(j)+(n-k)L(k+1)$ | Tail probes with optimum length $k$. Repeating the last key of a strictly increasing prefix attains the bound. | [`Subsequence.lis_fixed`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L424)<br>[`Subsequence.repeat_last`](../AlgorithmAnalysis/Sequences/Subsequence.lean#L503) |
| [Longest common subsequence (LCS)](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L103) | Exact | $mn$ | Interior cells for sequences of lengths $m,n$. | [`Grid.lcs_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L117) |
| [Shortest common supersequence (SCS)](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L309) | Exact | $mn$ | Interior cells for sequences of lengths $m,n$. | [`Grid.scs_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L380) |
| [Levenshtein edit distance](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L161) | Exact | $mn$ | Interior cells for sequences of lengths $m,n$. | [`Grid.edit_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L196) |

### Pattern matching

[Specifications and assumptions](algorithms.md#pattern-matching)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Failure table construction](../AlgorithmAnalysis/Sequences/Pattern.lean#L50) | Sharp maximum | $\max(0,2m-3)$ | Symbol comparisons for a pattern of length $m$. Binary patterns suffice. | [`Pattern.build_bound`](../AlgorithmAnalysis/Sequences/Pattern.lean#L240)<br>[`Pattern.build_sharp`](../AlgorithmAnalysis/Sequences/Pattern.lean#L433) |
| [Knuth–Morris–Pratt (KMP)](../AlgorithmAnalysis/Sequences/Pattern.lean#L59) | Sharp maximum | $2m-3+\max(0,2n-1)$ | Symbol comparisons for pattern length $m\ge 2$ and text length $n$, including preprocessing. The maxima for $m=0,1$ are $0,n$ on a ternary alphabet. | [`Pattern.kmp_worst_le`](../AlgorithmAnalysis/Sequences/Pattern.lean#L566)<br>[`Pattern.kmp_worst_attained`](../AlgorithmAnalysis/Sequences/Pattern.lean#L574) |

### Prefix coding

[Specifications and assumptions](algorithms.md#prefix-coding)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Huffman by linear selection](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L98) | Exact | $(n-1)^2$ | Weight comparisons for $n>0$ symbols. | [`Huffman.huffman_spec`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L447) |
| [Huffman with two queues](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L41) | Sharp maximum | $\max(0,2n-5)$ | Queue head comparisons for sorted weights. | [`Huffman.TwoQueue.sorted_bound`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L99)<br>[`Huffman.TwoQueue.sorted_sharp`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L143) |
| [Huffman with presorting](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L378) | Upper bound | $T(n)+\max(0,2n-5)$ | Weight comparisons for sorting and merging. | [`Huffman.TwoQueue.encode_bound`](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L406) |
| [Prefix code decoding](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L42)<br>[`Huffman.measuredDecode`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L53) | Upper bound | $b$ | Branch decisions on $b$ input bits. Exact on success. | [`Huffman.measuredDecode_spec`](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L61) |

## Data structures

### Queues and counters

[Specifications and assumptions](algorithms.md#queues-and-counters)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [FIFO queue from two stacks](../AlgorithmAnalysis/DataStructures/Queue.lean#L45)<br>[`Queue.step`](../AlgorithmAnalysis/DataStructures/Queue.lean#L33) | Sharp maximum | $\max(0,2n-1)$ | Requests and transfers for $n$ operations starting empty. | [`Queue.run_bound`](../AlgorithmAnalysis/DataStructures/Queue.lean#L84)<br>[`Queue.worst_iff`](../AlgorithmAnalysis/DataStructures/Queue.lean#L143) |
| [Binary counter](../AlgorithmAnalysis/DataStructures/Queue.lean#L186)<br>[`BinaryCounter.increment`](../AlgorithmAnalysis/DataStructures/Queue.lean#L180) | Exact | $2n-\operatorname{popcount}(n)$ | Bit flips for $n$ increments starting at zero. | [`BinaryCounter.run_spec`](../AlgorithmAnalysis/DataStructures/Queue.lean#L210) |

### Binary search trees

[Specifications and assumptions](algorithms.md#binary-search-trees)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Lookup](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L102) | Sharp maximum | $h$ | Node visits on a valid tree of height $h$. A deepest key attains the bound. | [`SearchTree.search_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L154)<br>[`SearchTree.search_height`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L297) |
| [Insertion](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L108) | Upper bound | $h$ | Node visits at initial height $h$. | [`SearchTree.put_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L174) |
| [Deletion](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L116)<br>[`SearchTree.popMin`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L35) | Upper bound | $h$ | Node visits at initial height $h$. | [`SearchTree.erase_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L250) |
| [Median rebuilding](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L42) | Exact | $n$ | Nodes constructed from an inorder list. The resulting height is $L(n+1)$. | [`SearchTree.balance_spec`](../AlgorithmAnalysis/DataStructures/SearchTree.lean#L77) |

### Segment trees

[Specifications and assumptions](algorithms.md#segment-trees)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Range products on a list](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L30)<br>[`RangeIndex.set`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L38)<br>[`RangeIndex.query`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L35) | Exact | $2^{L(n)}-1$ | Joins to build. An in-range update takes $L(n)$ joins and a query takes at most $\max(0,2L(n)-1)$. | [`RangeIndex.build_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L43)<br>[`RangeIndex.Represents.set_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L66)<br>[`RangeIndex.Represents.query_spec`](../AlgorithmAnalysis/DataStructures/RangeIndex.lean#L58) |
| [Segment tree construction](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L41) | Exact | $2^h-1$ | Joins for a tree of height $h$ with $2^h$ leaves. | [`SegmentTree.build_spec`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L80) |
| [Point update](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47) | Exact | $h$ | Joins for an in-range update. Out-of-range updates cost zero. | [`SegmentTree.set_spec`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L95) |
| [Range query](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | Sharp maximum | $\max(0,2h-1)$ | Joins for a half-open interval on $2^h$ leaves. | [`SegmentTree.query_worst`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L272) |

### Priority queues

[Specifications and assumptions](algorithms.md#priority-queues)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Leftist heap meld](../AlgorithmAnalysis/DataStructures/Leftist.lean#L46) | Upper bound | $\max(0,r+s-1)$ | Comparisons for right ranks $r,s$. Attained for equal ranks. | [`Leftist.Heap.meld_bound`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L128)<br>[`Leftist.Heap.meld_sharp`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L277) |
| [Leftist heap insertion](../AlgorithmAnalysis/DataStructures/Leftist.lean#L55) | Upper bound | $r$ | Key comparisons for initial right rank $r$. | [`Leftist.Heap.insert_spec`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L160) |
| [Leftist heap extract-min](../AlgorithmAnalysis/DataStructures/Leftist.lean#L215) | Upper bound | $2\ell(n+1)$ | Key comparisons for a heap of size $n$. | [`Leftist.Heap.extractMin_spec`](../AlgorithmAnalysis/DataStructures/Leftist.lean#L219) |
| [Hollow heap insertion](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L38) | Upper bound | $18$ | Real RAM instructions for a fresh key with space available. Reserve 18 credits as well. | [`RAM.HollowHeap.heapInsert_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L118) |
| [Hollow heap increase-key](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L43) | Upper bound | $87$ | Real RAM instructions for a nondecreasing key update with space available. Reserve 87 credits as well. | [`RAM.HollowHeap.heapIncrease_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L134) |
| [Hollow heap delete-max](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L90) | Amortized bound | $92(\ell(b)+1)$ | Real RAM instructions plus the change in potential, for a nonempty heap with allocation budget $b$. | [`RAM.HollowHeap.heapDeleteMax_spec`](../AlgorithmAnalysis/RAM/HollowHeap.lean#L162) |

### Disjoint sets

[Specifications and assumptions](algorithms.md#disjoint-sets)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Find](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L33) | Upper bound | $1+\ell(c)$ | Parent reads in a component of size $c$ under the size invariant. | [`Disjoint.Valid.component_bound`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L141) |
| [Union by size](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L38) | Upper bound | $2(1+\ell(n))$ | Parent reads on $n$ elements. | [`Disjoint.Valid.unite_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L240) |
| [Path compression](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L450) | Upper bound | $1+\ell(n)$ | Parent reads. Immediate lookup on the compressed path costs at most two reads. | [`Disjoint.Valid.compress_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L502)<br>[`Disjoint.Valid.find_after_compress`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L508) |
| [Incremental connectivity](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L44) | Upper bound | $2m(1+\ell(n))$ | Parent reads to apply $m$ unions to $n$ singletons. | [`Disjoint.stream_spec`](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L320) |

## Optimization and constraint solving

### Binomial coefficients

[Specifications and assumptions](algorithms.md#binomial-coefficients)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Pascal row prefix](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L58)<br>[`Pascal.row`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L25)<br>[`Pascal.advance`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L21) | Exact | $n\min(k,n-k)$ | Additions to obtain coefficient $k$ in row $n$. Zero if $k>n$. | [`Pascal.byRows_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L61) |
| [Pascal dependency rectangle](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L89) | Exact | $k(n-k)$ | Additions to obtain coefficient $k$ in row $n$. Zero if $k>n$. | [`Pascal.single_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L94) |

### Exact change and cutting

[Specifications and assumptions](algorithms.md#exact-change-and-cutting)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Minimum cost exact fill](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L115) | Exact | $nm$ | Candidate trials for target $n$ and $m$ stock entries. | [`Cutting.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L118) |
| [Coin change](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L139) | Exact | $nm$ | Denomination trials for target $n$ and $m$ entries. | [`Cutting.change_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L149) |
| [Rod cutting](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L160) | Exact | $nm$ | Offer trials for target length $n$ and $m$ offers. | [`Cutting.rod_spec`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L172) |

### Matrix chains

[Specifications and assumptions](algorithms.md#matrix-chains)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Matrix-chain multiplication order](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219)<br>[`MatrixChain.solve`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L190)<br>[`MatrixChain.step`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L84) | Exact | $(n^3-n)/6$ | Split trials to plan a product of $n$ matrices. Excludes matrix arithmetic. | [`MatrixChain.optimize_spec`](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L223) |

### Packing and partition

[Specifications and assumptions](algorithms.md#packing-and-partition)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [0/1 knapsack](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43) | Exact | $n(c+1)$ | Table cells for $n$ items at capacity $c$. | [`Packing.pack_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L111) |
| [Subset sum](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L46) | Exact | $n(c+1)$ | Table cells for $n$ entries and target $c$. | [`Packing.subsetSum_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L143) |
| [Equal partition](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L49) | Exact | $n(S/2+1)\ \text{or}\ 0$ | Table cells for even total $S$ or odd total, respectively. | [`Packing.partition_cost`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L181) |
| [Two-processor scheduling](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L240) | Exact | $n(\lfloor S/2\rfloor+1)$ | Table cells for $n$ jobs of total weight $S$. | [`Packing.balance_spec`](../AlgorithmAnalysis/DynamicProgramming/Packing.lean#L245) |

### Scheduling intervals

[Specifications and assumptions](algorithms.md#scheduling-intervals)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Earliest finish first](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L25) | Exact | $n$ | Compatibility tests in finish order. | [`Scheduling.greedy_spec`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L69) |
| [Weighted interval scheduling](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L151) | Sharp maximum | $n+\sum_{j=1}^n L(j)$ | Reward comparisons and successor probes in start order. Repeating a positive-duration job attains the bound. | [`Scheduling.solve_budget`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L326)<br>[`Scheduling.solve_sharp`](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L357) |

### Backtracking

[Specifications and assumptions](algorithms.md#backtracking)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Permutation search](../AlgorithmAnalysis/Core/Permute.lean#L109) | Sharp maximum | $P(n)$ | Extension and terminal tests on a list of length $n$. | [`Permute.Rule.solve_spec`](../AlgorithmAnalysis/Core/Permute.lean#L169)<br>[`Permute.Rule.sharp`](../AlgorithmAnalysis/Core/Permute.lean#L197)<br>[`Permute.budget_slack`](../AlgorithmAnalysis/Core/Permute.lean#L213) |
| [Finite domain search](../AlgorithmAnalysis/Core/Assign.lean#L69) | Upper bound | $B(m,n)$ | Extension and terminal tests for $n$ requests and domain sizes at most $m$. | [`Assign.Rule.run_spec`](../AlgorithmAnalysis/Core/Assign.lean#L99)<br>[`Assign.Rule.limit_bound`](../AlgorithmAnalysis/Core/Assign.lean#L82) |
| [Constraint satisfaction](../AlgorithmAnalysis/Core/Constraints.lean#L58) | Upper bound | $B(m,n)$ | Partial and final checks for a safe test and a covering list of length $n$ with domains of size at most $m$. | [`Assign.Problem.solve_spec`](../AlgorithmAnalysis/Core/Constraints.lean#L97)<br>[`Assign.Rule.limit_bound`](../AlgorithmAnalysis/Core/Assign.lean#L82) |
| [Binary constraints](../AlgorithmAnalysis/Core/Constraints.lean#L165) | Upper bound | $B(m,n)$ | Assignment and final tests for $n$ variables with $m$ values. | [`Assign.Binary.solve_spec`](../AlgorithmAnalysis/Core/Constraints.lean#L167) |
| [N-queens](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L248) | Upper bound | $B(n,n)$ | Assignment and final tests on an $n$ by $n$ board. | [`Queens.solve_spec`](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L250) |

## Reusable analysis

### Recurrences and repeated work

[Specifications and assumptions](algorithms.md#recurrences-and-repeated-work)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Measured fold](../AlgorithmAnalysis/Core/Cost.lean#L94) | Exact | $\sum_i c_i$ | Sum of state-independent step charges over the input list. | [`Measured.fold_exact`](../AlgorithmAnalysis/Core/Cost.lean#L146) |
| [Batch evaluation](../AlgorithmAnalysis/Core/Cost.lean#L118) | Exact | $\sum_i c_i$ | Sum of individual call costs in input order. | [`Measured.batch_exact`](../AlgorithmAnalysis/Core/Cost.lean#L122) |
| [Measured existential test](../AlgorithmAnalysis/Core/Predicates.lean#L15) | Upper bound | $\sum_i b_i$ | Predicate charges with per-element bounds $b_i$. Short circuits may skip a suffix. | [`Measured.any_spec`](../AlgorithmAnalysis/Core/Predicates.lean#L24) |
| [Measured filtering](../AlgorithmAnalysis/Core/Predicates.lean#L19) | Exact | $\sum_i c_i$ | Sum of the actual predicate charges for all occurrences. | [`Measured.filter_exact`](../AlgorithmAnalysis/Core/Predicates.lean#L35) |
| [Finite set filtering](../AlgorithmAnalysis/Core/Finite.lean#L17) | Exact | $\sum_{x\in S} c_x$ | Sum of predicate charges over the input set $S$. | [`Measured.filterSet_exact`](../AlgorithmAnalysis/Core/Finite.lean#L21) |
| [Table construction](../AlgorithmAnalysis/Core/Tabulate.lean#L61)<br>[`Measured.tabulate`](../AlgorithmAnalysis/Core/Tabulate.lean#L30) | Exact | $n$ | Entries materialized from $n$ indices, with unit charge per entry. | [`Measured.materialize_exact`](../AlgorithmAnalysis/Core/Tabulate.lean#L64) |
| [Rectangular table construction](../AlgorithmAnalysis/Core/Tabulate.lean#L69) | Exact | $nm$ | Entries materialized for $n$ rows and $m$ columns. | [`Measured.matrix_exact`](../AlgorithmAnalysis/Core/Tabulate.lean#L72) |
| [First match](../AlgorithmAnalysis/Core/Eliminate.lean#L18) | Sharp maximum | $n$ | Predicate calls. A first success at the last entry attains the bound. | [`Measured.first_spec`](../AlgorithmAnalysis/Core/Eliminate.lean#L23)<br>[`Measured.first_last`](../AlgorithmAnalysis/Core/Eliminate.lean#L35) |
| [Shrinking passes](../AlgorithmAnalysis/Core/Eliminate.lean#L45) | Upper bound | $n(n+1)/2$ | Work from size $n$ if a pass costs at most the current size. | [`Measured.eliminate_bound`](../AlgorithmAnalysis/Core/Eliminate.lean#L64) |
| [Choosing by cost bound](../AlgorithmAnalysis/Core/Choice.lean#L17) | Upper bound | $\min(a,b)$ | Shared cost unit for branches with budgets $a,b$ and a common postcondition. | [`Measured.cheaper_spec`](../AlgorithmAnalysis/Core/Choice.lean#L20) |
| [Divide and conquer](../AlgorithmAnalysis/Core/Divide.lean#L26) | Upper bound | $C(x)$ | Caller-supplied budget satisfying the local recurrence for each recursive case. | [`Divide.solve_spec`](../AlgorithmAnalysis/Core/Divide.lean#L69) |
| [Layered dynamic programming](../AlgorithmAnalysis/Core/Tabulate.lean#L84) | Exact | $knc$ | Charge for $k$ layers of $n$ cells at constant cost $c$ per cell. | [`Measured.layers_uniform`](../AlgorithmAnalysis/Core/Tabulate.lean#L118) |
| [Tables with earlier entries](../AlgorithmAnalysis/Core/History.lean#L17) | Exact | $\sum_{i=0}^{n-1} c_i$ | Charge when entry $i$ costs $c_i$ given the invariant for earlier entries. | [`Measured.fill_exact`](../AlgorithmAnalysis/Core/History.lean#L59) |
| [Minimum feasible candidate](../AlgorithmAnalysis/Core/Minimize.lean#L25) | Exact | $n$ | Trials over $n$ alternatives, including failures. | [`Minimize.run_spec`](../AlgorithmAnalysis/Core/Minimize.lean#L93) |
| [Suffix grid](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L34) | Exact | $mn$ | Interior cells for input lengths $m,n$, given a local recurrence. | [`Grid.solve_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L91) |
| [Parametric search](../AlgorithmAnalysis/Core/Parametric.lean#L26) | Upper bound | $L(n+1),\ cL(n+1)$ | Oracle calls and internal work for a monotone decision with per-call budget $c$. | [`Boundary.priced_spec`](../AlgorithmAnalysis/Core/Parametric.lean#L60) |

### Generic graph scans

[Specifications and assumptions](algorithms.md#generic-graph-scans)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Worklist expansion](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L37) | Upper bound | $s+R_0-R_f$ | Requests and entry visits. $s$ is the schedule length and $R_0,R_f$ are initial and final unprocessed row sizes in total. | [`Bounds.Expansion.run_spec`](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L42) |
| [Label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L55) | Upper bound | $n(n-1)/2+M$ | Selection comparisons and relaxations for safe edge actions. Exact when all vertices are settled. | [`Setting.goal_spec`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L251)<br>[`Setting.all_spec`](../AlgorithmAnalysis/Graphs/Rules/Setting.lean#L267) |
| [Priority scan on the real RAM](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18) | Upper bound | $293M+251n+92n\ell(n)+24$ | Real RAM instructions on represented lists, including heap operations. | [`Engine.generic_time`](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L229) |

### Joint costs and alternatives

[Specifications and assumptions](algorithms.md#joint-costs-and-alternatives)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Linear repricing](../AlgorithmAnalysis/Core/Joint.lean#L85)<br>[`Profile.price`](../AlgorithmAnalysis/Core/Joint.lean#L20) | Exact | $\sum_i w_i x_i$ | Total fee at price $w_i$ for each of the $x_i$ occurrences of event $i$. | [`Joint.charge_bind`](../AlgorithmAnalysis/Core/Joint.lean#L101) |
| [RAM instruction prices](../AlgorithmAnalysis/RAM/Charges.lean#L27) | Upper bound | $pk$ | Bill for a $k$-instruction trace under peak multiplier $p$. The bill is at least $k$. | [`Charges.transfer`](../AlgorithmAnalysis/RAM/Charges.lean#L53) |
| [Pareto pruning](../AlgorithmAnalysis/Profile/Basic.lean#L74)<br>[`Profile.measuredPrune`](../AlgorithmAnalysis/Profile/Work.lean#L33) | Exact | $n^2$ | Dominance tests on all ordered pairs of $n$ points, including self-pairs. | [`Profile.measuredPrune_exact`](../AlgorithmAnalysis/Profile/Work.lean#L35) |
| [Sequential composition](../AlgorithmAnalysis/Profile/Outcomes.lean#L135)<br>[`Profile.measuredSequence`](../AlgorithmAnalysis/Profile/Work.lean#L43) | Exact | $r^2$ | Dominance tests on $r$ distinct compatible outcomes. Excludes forming their union. | [`Profile.measuredSequence_exact`](../AlgorithmAnalysis/Profile/Work.lean#L47) |

### Scalar tests and price optimization

[Specifications and assumptions](algorithms.md#scalar-tests-and-price-optimization)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Symmetric chain decomposition](../AlgorithmAnalysis/Profile/Tests/Box.lean#L163)<br>[`Profile.measuredCode`](../AlgorithmAnalysis/Profile/Work.lean#L93)<br>[`Profile.chainPoint`](../AlgorithmAnalysis/Profile/Tests/Box.lean#L265) | Exact | $d$ | Residual rank subtractions while encoding a list of $d$ axes, after the initial sum. | [`Profile.measuredCode_exact`](../AlgorithmAnalysis/Profile/Work.lean#L95) |
| [Box comparison](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L24) | Minimum | $w$ | Monotone scalar tests needed for universal coverage on the box. $w$ is the middle rank size. This measures family size. | [`Profile.test_budget`](../AlgorithmAnalysis/Profile/Prices/Compile.lean#L169) |
| [Least chain price](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L102)<br>[`Profile.measuredRates`](../AlgorithmAnalysis/Profile/Work.lean#L58)<br>[`Profile.fee`](../AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L21) | Exact | $t$ | Constraint updates for $t$ chain points. Excludes evaluating the price functions. | [`Profile.measuredRates_exact`](../AlgorithmAnalysis/Profile/Work.lean#L61) |
| [Block price compilation](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L178)<br>[`Profile.Blocks.eval`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L38)<br>[`Profile.Blocks.test`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L199) | Exact | $dr$ | Entries written at compilation and read per evaluation, each for $d$ axes and a schedule of length $r$. | [`Profile.Blocks.compile_cost`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L183)<br>[`Profile.Blocks.response_cost`](../AlgorithmAnalysis/Profile/Prices/Blocks.lean#L187) |
| [Affordable chain partition](../AlgorithmAnalysis/Profile/Optimization/Partition.lean#L157) | Upper bound | $H(k,V)$ | Partition search tests with at most $k$ prices and box volume $V$. | [`Profile.Partition.solve_bound`](../AlgorithmAnalysis/Profile/Optimization/SearchBound.lean#L187) |
| [Minimum price ceiling](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L71)<br>[`Profile.Partition.feasible`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L56) | Upper bound | $S,\ SH(k,V)$ | Oracle calls and search tests at test limit $k$, with $S$ the sum of axis bounds. | [`Profile.Partition.ceiling_spec`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L81) |
| [Minimum test count](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L76) | Upper bound | $L(t+1),\ L(t+1)H(t-1,V)$ | Oracle calls and search tests at a fixed price ceiling for $t$ target points. | [`Profile.Partition.count_spec`](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L103) |

### Finite transition systems

[Specifications and assumptions](algorithms.md#finite-transition-systems)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Frontier iteration](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L186)<br>[`Profile.Network.step`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L133) | Upper bound | $(n+1)e+naw$ | Candidates on a system bounded by a box of middle rank size $w$, with $n$ states, $e$ exits and $a$ arcs. | [`Profile.Network.solve_bound`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L256) |
| [Per-state classification](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L120) | Exact | $C(n+1),\ (n-1)a$ | Candidates in $n+1$ rounds and propagation steps on $n$ states and $a$ arcs, respectively. | [`Profile.Network.classify_cost`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L145)<br>[`Profile.Network.run_cost`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L224) |
| [Per-coordinate peak](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L155) | Exact | $C(n+1),\ (n-1)a$ | Candidates in $n+1$ rounds and propagation steps for the specified coordinate. | [`Profile.Network.peak_cost`](../AlgorithmAnalysis/Profile/Systems/Queries.lean#L162)<br>[`Profile.Network.run_cost`](../AlgorithmAnalysis/Profile/Systems/Iteration.lean#L224) |

## Advanced algorithms

### Automata and reductions

[Specifications and assumptions](algorithms.md#automata-and-reductions)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Binary suffix determinization](../AlgorithmAnalysis/Advanced/Determinization.lean#L14)<br>[`LastBit.shift`](../AlgorithmAnalysis/Advanced/Determinization.lean#L21) | Minimum | $2^k$ | Deterministic states for k positive. | [`LastBit.equivalent`](../AlgorithmAnalysis/Advanced/Determinization.lean#L44)<br>[`LastBit.sharp`](../AlgorithmAnalysis/Advanced/Determinization.lean#L88) |
| [DFA equivalence](../AlgorithmAnalysis/Advanced/Product.lean#L116) | Upper bound | $pq$ | Product states for automata of sizes p and q. | [`DFACompare.short`](../AlgorithmAnalysis/Advanced/Product.lean#L98)<br>[`DFACompare.distinguish`](../AlgorithmAnalysis/Advanced/Product.lean#L136) |
| [One tape simulation](../AlgorithmAnalysis/Advanced/Tape.lean#L29) | Sharp maximum | $t+1$ | Distinct visited cells in t transitions, including the initial head. | [`Tape.budget`](../AlgorithmAnalysis/Advanced/Tape.lean#L37)<br>[`Tape.tight`](../AlgorithmAnalysis/Advanced/Tape.lean#L66) |
| [Independent set from three literals](../AlgorithmAnalysis/Advanced/Clauses.lean#L19) | Upper bound | $3m+9\binom{m}{2}$ | Edges for m clauses including the clause triangles. | [`Clauses.reduction`](../AlgorithmAnalysis/Advanced/Clauses.lean#L24)<br>[`Clauses.size`](../AlgorithmAnalysis/Advanced/Clauses.lean#L60) |
| [Vertex cover to subset sum](../AlgorithmAnalysis/Advanced/CoverSum.lean#L14)<br>[`CoverSum.digits`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L47)<br>[`CoverSum.vertex`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L91) | Exact | $(n+k+m+1)(m+1)$ | Digits for n vertices, m edges and budget k. | [`CoverSum.reduction`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L53)<br>[`CoverSum.subset`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L109)<br>[`CoverSum.output`](../AlgorithmAnalysis/Advanced/CoverSum.lean#L124) |
| [Three colors from three literals](../AlgorithmAnalysis/Advanced/Coloring.lean#L27) | Exact | $3+3n+10m$ | Edge entries for n variables and m clauses. | [`ClauseGraph.size`](../AlgorithmAnalysis/Advanced/Coloring.lean#L33)<br>[`ClauseGraph.normalize`](../AlgorithmAnalysis/Advanced/Coloring.lean#L57)<br>[`ClauseGraph.sound`](../AlgorithmAnalysis/Advanced/Coloring.lean#L72)<br>[`ClauseGraph.complete`](../AlgorithmAnalysis/Advanced/Coloring.lean#L90)<br>[`Clauses.color_reduction`](../AlgorithmAnalysis/Advanced/Clauses.lean#L100) |
| [Three peg Hanoi](../AlgorithmAnalysis/Advanced/Hanoi.lean#L26) | Minimum | $2^n-1$ | Single disk moves for n disks. | [`Hanoi.transfer`](../AlgorithmAnalysis/Advanced/Hanoi.lean#L84)<br>[`Hanoi.optimal`](../AlgorithmAnalysis/Advanced/Hanoi.lean#L97) |

### Decomposition and tables

[Specifications and assumptions](algorithms.md#decomposition-and-tables)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Karatsuba multiplication](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L25) | Exact | $3^k$ | Base products at recursion depth k. | [`Karatsuba.halves`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L39)<br>[`Karatsuba.correct`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L57)<br>[`Karatsuba.count`](../AlgorithmAnalysis/Advanced/Karatsuba.lean#L76) |
| [Karatsuba bit cells](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L116)<br>[`BinaryProduct.digit`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L11)<br>[`BinaryProduct.ripple`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L24)<br>[`BinaryProduct.gap`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L78)<br>[`BinaryProduct.join`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L112) | Exact | $(23\cdot3^k-20\cdot2^k-1)/2$ | Fixed-size bit cells including one-bit products, multiplexers, ripple steps and sign combinations. | [`BinaryProduct.carry`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L14)<br>[`BinaryProduct.scan`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L33)<br>[`BinaryProduct.decode`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L59)<br>[`BinaryProduct.difference`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L84)<br>[`BinaryProduct.combine`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L152)<br>[`BinaryProduct.verified`](../AlgorithmAnalysis/Advanced/BinaryProduct.lean#L188) |
| [Recursive Fibonacci](../AlgorithmAnalysis/Advanced/Tables.lean#L14) | Exact | $2F_{n+1}-1$ | Function invocations. | [`FibTable.naive_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L22) |
| [Two entry Fibonacci table](../AlgorithmAnalysis/Advanced/Tables.lean#L48) | Exact | $\max(0,n-1)$ | Integer additions. | [`FibTable.tabulate_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L52) |
| [Word segmentation](../AlgorithmAnalysis/Advanced/Breaks.lean#L73)<br>[`Breaks.table`](../AlgorithmAnalysis/Advanced/Breaks.lean#L56) | Exact | $n(n+1)/2$ | Dictionary calls on a string of length n. | [`Breaks.cuts`](../AlgorithmAnalysis/Advanced/Breaks.lean#L82)<br>[`Breaks.segment`](../AlgorithmAnalysis/Advanced/Breaks.lean#L76) |
| [Tree independent set](../AlgorithmAnalysis/Advanced/Tables.lean#L80) | Exact | $n$ | Score comparisons at n nonempty nodes. | [`TreePacking.solve_exact`](../AlgorithmAnalysis/Advanced/Tables.lean#L92) |
| [Line breaking](../AlgorithmAnalysis/Advanced/Breaks.lean#L56) | Exact | $n(n+1)/2$ | Interval trials for n words. | [`Breaks.cell_spec`](../AlgorithmAnalysis/Advanced/Breaks.lean#L30)<br>[`Breaks.exact`](../AlgorithmAnalysis/Advanced/Breaks.lean#L58) |
| [Radix two FFT](../AlgorithmAnalysis/Advanced/Butterfly.lean#L33) | Exact | $k2^k/2$ | Butterflies for $2^k$ coefficients. | [`RadixTwo.parity`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L15)<br>[`RadixTwo.correct`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L46)<br>[`RadixTwo.cost`](../AlgorithmAnalysis/Advanced/Butterfly.lean#L65) |
| [Strassen multiplication](../AlgorithmAnalysis/Advanced/Strassen.lean#L52)<br>[`Strassen.step`](../AlgorithmAnalysis/Advanced/Strassen.lean#L19) | Exact | $7^k$ | Scalar products at side length $2^k$. | [`Strassen.lift_exact`](../AlgorithmAnalysis/Advanced/Strassen.lean#L34)<br>[`Strassen.exact_count`](../AlgorithmAnalysis/Advanced/Strassen.lean#L58) |
| [Discrete Frechet distance](../AlgorithmAnalysis/Advanced/Frechet.lean#L26) | Exact | $mn$ | Grid cells for two sequences of lengths m and n. | [`Frechet.exact`](../AlgorithmAnalysis/Advanced/Frechet.lean#L28) |

### Amortization and sharing

[Specifications and assumptions](algorithms.md#amortization-and-sharing)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Doubling arrays](../AlgorithmAnalysis/Advanced/Amortized.lean#L14) | Sharp maximum | $2n-3$ | Upper bound on copied old entries for $n\ge2$, attained at $n=2^k+1$. | [`Doubling.invariant`](../AlgorithmAnalysis/Advanced/Amortized.lean#L20)<br>[`Doubling.strict`](../AlgorithmAnalysis/Advanced/Amortized.lean#L36)<br>[`Doubling.full`](../AlgorithmAnalysis/Advanced/Amortized.lean#L40)<br>[`Doubling.spike`](../AlgorithmAnalysis/Advanced/Amortized.lean#L50) |
| [Binomial heap insertion](../AlgorithmAnalysis/Advanced/Amortized.lean#L107)<br>[`RankCarry.insert`](../AlgorithmAnalysis/Advanced/Amortized.lean#L65) | Exact | $n-\operatorname{popcount}(n)$ | Equal-rank links. | [`RankCarry.pop_mass`](../AlgorithmAnalysis/Advanced/Amortized.lean#L84)<br>[`RankCarry.insert_exact`](../AlgorithmAnalysis/Advanced/Amortized.lean#L101)<br>[`RankCarry.build_exact`](../AlgorithmAnalysis/Advanced/Amortized.lean#L111) |
| [Persistent range products](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47)<br>[`SegmentTree.query`](../AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | Exact | $h+1$ | Fresh nodes under structural sharing for $2^h$ leaves. | [`SegmentTree.path_copy`](../AlgorithmAnalysis/Advanced/Persistence.lean#L19)<br>[`SegmentTree.versions`](../AlgorithmAnalysis/Advanced/Persistence.lean#L40) |

### Finite sample bounds

[Specifications and assumptions](algorithms.md#finite-sample-bounds)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Freivalds verification](../AlgorithmAnalysis/Advanced/Freivalds.lean#L87) | Exact | $3rn^2$ | Scalar products in three dense matrix-vector passes per trial. | [`Freivalds.test_spec`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L94)<br>[`Freivalds.complete`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L108)<br>[`Freivalds.sound`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L111)<br>[`Freivalds.cost`](../AlgorithmAnalysis/Advanced/Freivalds.lean#L101) |
| [Bloom filter lookup](../AlgorithmAnalysis/Advanced/Bloom.lean#L17) | Exact | $\sum_{j=0}^{k-1}(x/m)^j$ | Mean probes until a miss or the cap k. | [`Bloom.correct`](../AlgorithmAnalysis/Advanced/Bloom.lean#L25)<br>[`Bloom.totals`](../AlgorithmAnalysis/Advanced/Bloom.lean#L51)<br>[`Bloom.mixture`](../AlgorithmAnalysis/Advanced/Bloom.lean#L72) |
| [Chained lookup](../AlgorithmAnalysis/Advanced/Hashing.lean#L33) | Upper bound | $1+n/m$ | Expected probes including the bucket access. | [`Hashing.budget`](../AlgorithmAnalysis/Advanced/Hashing.lean#L23)<br>[`Hashing.chaining`](../AlgorithmAnalysis/Advanced/Hashing.lean#L36) |
| [Two level perfect hashing](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L229)<br>[`PerfectHash.construction`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L198)<br>[`PerfectHash.cells`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L150) | Upper bound | $18n$ | Expected construction units. The bound holds uniformly over accepted first seeds for the secondary cost. | [`PerfectHash.collisions`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L25)<br>[`PerfectHash.energy`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L48)<br>[`PerfectHash.first`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L77)<br>[`PerfectHash.second`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L93)<br>[`PerfectHash.retry`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L119)<br>[`PerfectHash.accept`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L137)<br>[`PerfectHash.construct`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L188)<br>[`PerfectHash.expected`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L204)<br>[`PerfectHash.address`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L172)<br>[`PerfectHash.realize`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L236)<br>[`PerfectHash.space`](../AlgorithmAnalysis/Advanced/PerfectHash.lean#L278)<br>[`Hashing.fks`](../AlgorithmAnalysis/Advanced/Hashing.lean#L55) |
| [Count Min sketch](../AlgorithmAnalysis/Advanced/Hashing.lean#L113)<br>[`Hashing.counters`](../AlgorithmAnalysis/Advanced/Hashing.lean#L93)<br>[`Hashing.add`](../AlgorithmAnalysis/Advanced/Hashing.lean#L96) | Upper bound | $2^{-r}$ | Failure probability for a fixed key. | [`Hashing.update`](../AlgorithmAnalysis/Advanced/Hashing.lean#L100)<br>[`Hashing.row`](../AlgorithmAnalysis/Advanced/Hashing.lean#L119)<br>[`Hashing.count_min`](../AlgorithmAnalysis/Advanced/Hashing.lean#L67)<br>[`Hashing.sketch`](../AlgorithmAnalysis/Advanced/Hashing.lean#L127) |

### Search and optimization

[Specifications and assumptions](algorithms.md#search-and-optimization)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Ford Fulkerson path choice](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L27)<br>[`Diamond.send`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L33) | Sharp maximum | $2U$ | Successful augmentations on the four-vertex family. | [`Diamond.augment`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L39)<br>[`Diamond.bound`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L49)<br>[`Diamond.alternating`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L59)<br>[`Diamond.extremes`](../AlgorithmAnalysis/Advanced/FlowChoice.lean#L68) |
| [Hop limited shortest walks](../AlgorithmAnalysis/Advanced/Layered.lean#L44) | Exact | $k(V+E)$ | Vertex and incoming adjacency visits for k rounds. | [`HopLimit.exact`](../AlgorithmAnalysis/Advanced/Layered.lean#L52)<br>[`HopLimit.cost`](../AlgorithmAnalysis/Advanced/Layered.lean#L83) |
| [Regular language constrained BFS](../AlgorithmAnalysis/Advanced/Product.lean#L24) | Upper bound | $qE$ | Scanned adjacency entries for q automaton states. | [`ProductWalk.answer`](../AlgorithmAnalysis/Advanced/Product.lean#L49)<br>[`ProductWalk.size`](../AlgorithmAnalysis/Advanced/Product.lean#L64)<br>[`ProductWalk.visits`](../AlgorithmAnalysis/Advanced/Product.lean#L74) |
| [Primal dual LP certificates](../AlgorithmAnalysis/Advanced/Duality.lean#L40) | Exact | $2mn+m+n$ | Scalar multiplications for a dense matrix with m rows and n columns. | [`LinearCertificate.weak`](../AlgorithmAnalysis/Advanced/Duality.lean#L24)<br>[`LinearCertificate.optimal`](../AlgorithmAnalysis/Advanced/Duality.lean#L56)<br>[`LinearCertificate.exact_cost`](../AlgorithmAnalysis/Advanced/Duality.lean#L50) |
| [Weighted vertex cover rounding](../AlgorithmAnalysis/Advanced/Duality.lean#L65) | Correctness only | n/a | Result specification | [`HalfCover.cover`](../AlgorithmAnalysis/Advanced/Duality.lean#L67) |
| [List scheduling](../AlgorithmAnalysis/Advanced/Scheduling.lean#L42) | Correctness only | n/a | Result specification | [`ListSchedule.jobs`](../AlgorithmAnalysis/Advanced/Scheduling.lean#L49) |

### Selection and summaries

[Specifications and assumptions](algorithms.md#selection-and-summaries)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Uniform pivot Quicksort](../AlgorithmAnalysis/Advanced/QuickMean.lean#L17) | Exact | $2(n+1)H_n-4n$ | Expected comparisons with one per nonpivot key. | [`PivotMean.prefix_sum`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L29)<br>[`PivotMean.reflect`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L40)<br>[`PivotMean.exact`](../AlgorithmAnalysis/Advanced/QuickMean.lean#L45) |
| [Subset sum by convolution](../AlgorithmAnalysis/Advanced/Convolution.lean#L23) | Correctness only | n/a | Result specification | [`SumProduct.merge`](../AlgorithmAnalysis/Advanced/Convolution.lean#L25) |
| [Wildcard correlations](../AlgorithmAnalysis/Advanced/Convolution.lean#L52) | Correctness only | n/a | Result specification | [`Wildcard.match_iff`](../AlgorithmAnalysis/Advanced/Convolution.lean#L55) |
| [Batched wildcard FFT](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L159)<br>[`FastWildcard.corr`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L65)<br>[`FastWildcard.batch`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L151)<br>[`FastWildcard.block`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L112)<br>[`FastWildcard.depth`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L128) | Upper bound | $118n(1+\lceil\log_2 m\rceil)$ | Field operations and zero tests for all valid offsets with positive pattern length m and text length n, including padding to the next transform size. | [`FastWildcard.grid`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L27)<br>[`FastWildcard.reverse_grid`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L37)<br>[`FastWildcard.orthogonal`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L45)<br>[`FastWildcard.recover`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L82)<br>[`FastWildcard.at_offset`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L117)<br>[`FastWildcard.capacity`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L129)<br>[`FastWildcard.butterflies`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L143)<br>[`FastWildcard.covered`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L162)<br>[`FastWildcard.match_iff`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L167)<br>[`FastWildcard.price`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L184)<br>[`FastWildcard.total`](../AlgorithmAnalysis/Advanced/FastWildcard.lean#L197) |
| [Rabin Karp verification](../AlgorithmAnalysis/Advanced/Convolution.lean#L82)<br>[`Rolling.work`](../AlgorithmAnalysis/Advanced/Convolution.lean#L100) | Sharp maximum | $(n+1-m)m$ | Symbol comparisons on hits for pattern length m. | [`Rolling.update`](../AlgorithmAnalysis/Advanced/Convolution.lean#L84)<br>[`Rolling.worst`](../AlgorithmAnalysis/Advanced/Convolution.lean#L105)<br>[`Rolling.sharp`](../AlgorithmAnalysis/Advanced/Convolution.lean#L120) |
| [Heavy light decomposition](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L133)<br>[`ChainQueries.pieces`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L39)<br>[`ChainQueries.evaluate`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L114) | Upper bound | $2(2h+1)\lfloor\log_2(n+1)\rfloor$ | Segment tree products including fragment joins over the two ancestor paths in a height h index. The common ancestor is counted in each side. | [`ChainQueries.layout`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L50)<br>[`ChainQueries.extract`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L84)<br>[`ChainQueries.ranges`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L121)<br>[`ChainQueries.path_product`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L136)<br>[`ChainQueries.two_sides`](../AlgorithmAnalysis/Advanced/ChainQueries.lean#L152)<br>[`Heavy.bound`](../AlgorithmAnalysis/Advanced/Heavy.lean#L19)<br>[`Heavy.sharp`](../AlgorithmAnalysis/Advanced/Heavy.lean#L28)<br>[`Heavy.chain_count`](../AlgorithmAnalysis/Advanced/Heavy.lean#L90) |
| [MinHash](../AlgorithmAnalysis/Advanced/MinHash.lean#L54) | Correctness only | n/a | Result specification | [`MinHash.exchange`](../AlgorithmAnalysis/Advanced/MinHash.lean#L35) |
| [Misra Gries](../AlgorithmAnalysis/Advanced/Counters.lean#L29) | Upper bound | $k-1$ | Live counters after every prefix, for positive k. | [`MisraGries.invariant`](../AlgorithmAnalysis/Advanced/Counters.lean#L36)<br>[`MisraGries.heavy`](../AlgorithmAnalysis/Advanced/Counters.lean#L87) |
| [Two table cuckoo lookup](../AlgorithmAnalysis/Advanced/TwoTables.lean#L19) | Sharp maximum | $2$ | Table probes. | [`Cuckoo.lookup`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L22)<br>[`Cuckoo.impossible`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L27)<br>[`Cuckoo.rebuild`](../AlgorithmAnalysis/Advanced/TwoTables.lean#L34) |

### Parsing and optimization

[Specifications and assumptions](algorithms.md#parsing-and-optimization)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [CYK chart](../AlgorithmAnalysis/Advanced/CYK.lean#L86) | Exact | $n\binom{n}{2}g_2$ | Split tests for $g_2$ binary rules. | [`CYK.cell_ok`](../AlgorithmAnalysis/Advanced/CYK.lean#L46)<br>[`CYK.exact`](../AlgorithmAnalysis/Advanced/CYK.lean#L88)<br>[`CYK.storage`](../AlgorithmAnalysis/Advanced/CYK.lean#L96) |
| [Merge inversion count](../AlgorithmAnalysis/Advanced/Inversions.lean#L97) | Upper bound | $n\lceil\log_2 n\rceil$ | Key comparisons in merging. | [`InversionCount.spec`](../AlgorithmAnalysis/Advanced/Inversions.lean#L55)<br>[`InversionCount.correct`](../AlgorithmAnalysis/Advanced/Inversions.lean#L99)<br>[`InversionCount.decreasing`](../AlgorithmAnalysis/Advanced/Inversions.lean#L130) |
| [Held Karp tour](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L121) | Upper bound | $n^2 2^{n-1}$ | Successor trials for n cities including the fixed home. | [`HeldKarp.possible`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L27)<br>[`HeldKarp.cell_spec`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L45)<br>[`HeldKarp.build_spec`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L83)<br>[`HeldKarp.exact`](../AlgorithmAnalysis/Advanced/HeldKarp.lean#L125) |
| [Earliest due date](../AlgorithmAnalysis/Advanced/DueDates.lean#L66) | Correctness only | n/a | Result specification | [`DueDates.necessary`](../AlgorithmAnalysis/Advanced/DueDates.lean#L26) |
| [Array heap construction](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L40)<br>[`HeapBuild.sift`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L19)<br>[`HeapBuild.descending`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L123)<br>[`HeapBuild.up`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L72) | Upper bound | $n-\operatorname{popcount}(n)$ | Downward edges in bottom-up construction. | [`HeapBuild.path`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L28)<br>[`HeapBuild.account`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L49)<br>[`HeapBuild.bottom_up`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L65)<br>[`HeapBuild.ascend`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L81)<br>[`HeapBuild.run`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L130)<br>[`HeapBuild.repeated`](../AlgorithmAnalysis/Advanced/HeapBuild.lean#L143)<br>[`HeapPaths.floyd`](../AlgorithmAnalysis/Advanced/HeapPaths.lean#L64)<br>[`HeapPaths.log_cost`](../AlgorithmAnalysis/Advanced/HeapPaths.lean#L74) |
| [Farthest first centers](../AlgorithmAnalysis/Advanced/Centers.lean#L27) | Exact | $nk$ | Distance evaluations on n clients with k positive. | [`Centers.far`](../AlgorithmAnalysis/Advanced/Centers.lean#L23)<br>[`Centers.run_spec`](../AlgorithmAnalysis/Advanced/Centers.lean#L41)<br>[`Centers.approximation`](../AlgorithmAnalysis/Advanced/Centers.lean#L71) |
| [Weighted Max Cut](../AlgorithmAnalysis/Advanced/MaxCut.lean#L67) | Exact | $2E$ | Neighbor inspections in the two scans for each vertex. | [`MaxCut.expectation`](../AlgorithmAnalysis/Advanced/MaxCut.lean#L113)<br>[`MaxCut.guarantee`](../AlgorithmAnalysis/Advanced/MaxCut.lean#L74) |

### Storage and matching

[Specifications and assumptions](algorithms.md#storage-and-matching)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Compact suffix tree](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L20)<br>[`SuffixSpace.readEdge`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L16)<br>[`SuffixSpace.radix`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L25)<br>[`SuffixSpace.nodes`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L23)<br>[`SuffixSpace.leaves`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L27) | Upper bound | $2n-1$ | Nodes for n nonempty suffixes spelling n(n+1)/2 characters. | [`SuffixSpace.compact`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L31)<br>[`SuffixSpace.storage`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L43)<br>[`SuffixSpace.separate`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L42)<br>[`SuffixSpace.branch`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L54)<br>[`SuffixSpace.create`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L74)<br>[`SuffixSpace.index`](../AlgorithmAnalysis/Advanced/SuffixIndex.lean#L169) |
| [Bottom up red black trees](../AlgorithmAnalysis/Advanced/RedBlack.lean#L206)<br>[`RedBlack.put`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L168)<br>[`RedBlack.erase`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L339)<br>[`RedBlack.atBlack`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L119)<br>[`RedBlack.blackFix`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L245)<br>[`RedBlack.raiseDebt`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L293) | Sharp maximum | $2,\;3$ | Rotations for insertion and deletion respectively, with explicit valid inputs attaining both. | [`RedBlackHeight.logarithmic`](../AlgorithmAnalysis/Advanced/TreeSpace.lean#L86)<br>[`RedBlack.insert`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L173)<br>[`RedBlack.insertion`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L210)<br>[`RedBlack.nephews`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L261)<br>[`RedBlack.repair`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L301)<br>[`RedBlack.erase_spec`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L391)<br>[`RedBlack.deletion`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L399)<br>[`RedBlack.sharp_add`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L419)<br>[`RedBlack.sharp_erase`](../AlgorithmAnalysis/Advanced/RedBlack.lean#L424) |
| [B tree lookup](../AlgorithmAnalysis/Advanced/Blocks.lean#L37) | Upper bound | $2+\lfloor\log_B n\rfloor$ | Block reads for n records, B at least two. | [`BlockTree.exact`](../AlgorithmAnalysis/Advanced/Blocks.lean#L41)<br>[`BlockTree.capacity`](../AlgorithmAnalysis/Advanced/Blocks.lean#L58)<br>[`BlockTree.logarithmic`](../AlgorithmAnalysis/Advanced/Blocks.lean#L81) |
| [Gale Shapley proposals](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L20)<br>[`Deferred.free`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L23) | Upper bound | $n^2-n+1$ | Distinct proposals for n participants on each side. | [`Deferred.invariant`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L32)<br>[`Deferred.before_last`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L77)<br>[`Deferred.proposals`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L86)<br>[`Deferred.terminate`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L116)<br>[`Deferred.proposer_optimal`](../AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L153) |

### Approximation and verification

[Specifications and assumptions](algorithms.md#approximation-and-verification)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Polynomial identity testing](../AlgorithmAnalysis/Advanced/Identity.lean#L18) | Upper bound | $(d/q)^r$ | False acceptance probability for r independent trials. | [`IdentityTest.complete`](../AlgorithmAnalysis/Advanced/Identity.lean#L22)<br>[`IdentityTest.transcripts`](../AlgorithmAnalysis/Advanced/Identity.lean#L26)<br>[`IdentityTest.sound`](../AlgorithmAnalysis/Advanced/Identity.lean#L32) |
| [Value scaled knapsack](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L103) | Upper bound | $n(n^2d+1)$ | Dynamic programming cells. The final budget scan and preprocessing are separate. | [`ProfitScaling.inverse_exact`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L28)<br>[`ProfitScaling.rounding`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L82)<br>[`ProfitScaling.approximation`](../AlgorithmAnalysis/Advanced/ScaledPacking.lean#L107) |

### Terminal separation

[Specifications and assumptions](algorithms.md#terminal-separation)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Minimum isolating cuts](../AlgorithmAnalysis/Advanced/Isolation.lean#L157)<br>[`Isolation.region`](../AlgorithmAnalysis/Advanced/Isolation.lean#L48)<br>[`Isolation.cut`](../AlgorithmAnalysis/Advanced/Isolation.lean#L22) | Upper bound | $\lceil\log_2 k\rceil+1$ | Minimum cut queries in the oracle reduction. | [`Isolation.codes`](../AlgorithmAnalysis/Advanced/Isolation.lean#L18)<br>[`Isolation.submodular`](../AlgorithmAnalysis/Advanced/Isolation.lean#L26)<br>[`Isolation.symmetric`](../AlgorithmAnalysis/Advanced/Isolation.lean#L36)<br>[`Isolation.disjoint`](../AlgorithmAnalysis/Advanced/Isolation.lean#L51)<br>[`Isolation.localize`](../AlgorithmAnalysis/Advanced/Isolation.lean#L80)<br>[`Isolation.optimal`](../AlgorithmAnalysis/Advanced/Isolation.lean#L110)<br>[`Isolation.batch`](../AlgorithmAnalysis/Advanced/Isolation.lean#L127)<br>[`Isolation.calls`](../AlgorithmAnalysis/Advanced/Isolation.lean#L162) |
| [Multiway cut partition](../AlgorithmAnalysis/Advanced/Multiway.lean#L44) | Correctness only | n/a | Result specification | [`Multiway.twice`](../AlgorithmAnalysis/Advanced/Multiway.lean#L24) |

### Sampling and contraction

[Specifications and assumptions](algorithms.md#sampling-and-contraction)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Uniform reservoir](../AlgorithmAnalysis/Advanced/Reservoir.lean#L16)<br>[`Reservoir.ways`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L47)<br>[`Reservoir.histories`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L74) | Exact | $k$ | Stored indices, excluding the stream counter and a random draw. | [`Reservoir.stored`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L18)<br>[`Reservoir.reverse_step`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L21)<br>[`Reservoir.uniform`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L51)<br>[`Reservoir.normalization`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L78)<br>[`Reservoir.probability`](../AlgorithmAnalysis/Advanced/Reservoir.lean#L86) |
| [Random contraction](../AlgorithmAnalysis/Advanced/Contraction.lean#L93)<br>[`Contraction.live`](../AlgorithmAnalysis/Advanced/Contraction.lean#L17)<br>[`Contraction.merge`](../AlgorithmAnalysis/Advanced/Contraction.lean#L18) | Correctness only | n/a | Result specification | [`Contraction.shrink`](../AlgorithmAnalysis/Advanced/Contraction.lean#L23) |
| [Boruvka edge scans](../AlgorithmAnalysis/Advanced/Boruvka.lean#L62) | Upper bound | $m\lfloor\log_2 n\rfloor$ | Edge inspections, with at most m entries per round and n initially active components. | [`Boruvka.half`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L20)<br>[`Boruvka.cost`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L43)<br>[`Boruvka.scans`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L52)<br>[`Boruvka.total`](../AlgorithmAnalysis/Advanced/Boruvka.lean#L64) |
| [Nearest neighbor by split planes](../AlgorithmAnalysis/Advanced/KDTree.lean#L117)<br>[`KDTree.build`](../AlgorithmAnalysis/Advanced/KDTree.lean#L62) | Exact | $2^h-1$ | Point distances for a perfect tree of height h. | [`KDTree.unit`](../AlgorithmAnalysis/Advanced/KDTree.lean#L18)<br>[`KDTree.inside`](../AlgorithmAnalysis/Advanced/KDTree.lean#L24)<br>[`KDTree.distinct`](../AlgorithmAnalysis/Advanced/KDTree.lean#L51)<br>[`KDTree.interval`](../AlgorithmAnalysis/Advanced/KDTree.lean#L87)<br>[`KDTree.balanced`](../AlgorithmAnalysis/Advanced/KDTree.lean#L98)<br>[`KDTree.visit`](../AlgorithmAnalysis/Advanced/KDTree.lean#L130)<br>[`KDTree.worst`](../AlgorithmAnalysis/Advanced/KDTree.lean#L144) |
| [LRU and optimal paging](../AlgorithmAnalysis/Advanced/Paging.lean#L22)<br>[`Paging.touch`](../AlgorithmAnalysis/Advanced/Paging.lean#L20)<br>[`Paging.cache`](../AlgorithmAnalysis/Advanced/Paging.lean#L17) | Upper bound | $km+b-p$ | LRU misses against a schedule with m misses and capacity k. | [`Paging.tick`](../AlgorithmAnalysis/Advanced/Paging.lean#L30)<br>[`Paging.capacity`](../AlgorithmAnalysis/Advanced/Paging.lean#L43)<br>[`Paging.resident`](../AlgorithmAnalysis/Advanced/Paging.lean#L61)<br>[`Paging.extend`](../AlgorithmAnalysis/Advanced/Paging.lean#L74)<br>[`Paging.compare`](../AlgorithmAnalysis/Advanced/Paging.lean#L94)<br>[`Paging.competitive`](../AlgorithmAnalysis/Advanced/Paging.lean#L118) |

### Sequence and packing bounds

[Specifications and assumptions](algorithms.md#sequence-and-packing-bounds)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Kasai longest common prefixes](../AlgorithmAnalysis/Advanced/Kasai.lean#L87)<br>[`Kasai.lcp`](../AlgorithmAnalysis/Advanced/Kasai.lean#L14)<br>[`Kasai.tests`](../AlgorithmAnalysis/Advanced/Kasai.lean#L18) | Upper bound | $2n$ | Character comparisons over all n suffixes, using offsets into indexed text. | [`Kasai.offset`](../AlgorithmAnalysis/Advanced/Kasai.lean#L22)<br>[`Kasai.interval`](../AlgorithmAnalysis/Advanced/Kasai.lean#L45)<br>[`Kasai.carry`](../AlgorithmAnalysis/Advanced/Kasai.lean#L66)<br>[`Kasai.amortized`](../AlgorithmAnalysis/Advanced/Kasai.lean#L96)<br>[`Kasai.linear`](../AlgorithmAnalysis/Advanced/Kasai.lean#L107)<br>[`Kasai.quadratic`](../AlgorithmAnalysis/Advanced/Kasai.lean#L157) |
| [Weighted greedy set cover](../AlgorithmAnalysis/Advanced/SetCover.lean#L47)<br>[`SetCover.family`](../AlgorithmAnalysis/Advanced/SetCover.lean#L104) | Correctness only | n/a | Result specification | [`SetCover.harmonic_gain`](../AlgorithmAnalysis/Advanced/SetCover.lean#L13) |
| [First fit decreasing](../AlgorithmAnalysis/Advanced/FirstFit.lean#L18)<br>[`FirstFit.place`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L14)<br>[`FirstFit.price`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L68) | Correctness only | n/a | Result specification | [`FirstFit.insert_ok`](../AlgorithmAnalysis/Advanced/FirstFit.lean#L24) |
| [Nuts and bolts](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L144)<br>[`NutsBolts.nuts`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L16)<br>[`NutsBolts.bolts`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L18) | Exact | $4(n+1)H_n-7n$ | Expected cross comparisons on n matched pairs. | [`NutsBolts.split`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L39)<br>[`NutsBolts.exists_matching`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L82)<br>[`NutsBolts.correct`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L95)<br>[`NutsBolts.ranks`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L121)<br>[`NutsBolts.identity`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L150)<br>[`NutsBolts.exact`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L184)<br>[`NutsBolts.harmonic_bound`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L204)<br>[`NutsBolts.logarithmic`](../AlgorithmAnalysis/Advanced/NutsBolts.lean#L224) |
| [Groups of five](../AlgorithmAnalysis/Advanced/Five.lean#L112)<br>[`Five.left`](../AlgorithmAnalysis/Advanced/Five.lean#L14)<br>[`Five.right`](../AlgorithmAnalysis/Advanced/Five.lean#L15) | Upper bound | $30n-3$ | Worst-case comparisons for nonempty inputs in this implementation of median of medians. | [`Five.rank`](../AlgorithmAnalysis/Advanced/Five.lean#L18)<br>[`Five.group`](../AlgorithmAnalysis/Advanced/Five.lean#L32)<br>[`Five.groups`](../AlgorithmAnalysis/Advanced/Five.lean#L43)<br>[`Five.charge`](../AlgorithmAnalysis/Advanced/Five.lean#L56)<br>[`Five.discard`](../AlgorithmAnalysis/Advanced/Five.lean#L82)<br>[`Five.budget`](../AlgorithmAnalysis/Advanced/Five.lean#L127)<br>[`Five.lift_left`](../AlgorithmAnalysis/Advanced/Five.lean#L135)<br>[`Five.lift_right`](../AlgorithmAnalysis/Advanced/Five.lean#L142)<br>[`Five.verified`](../AlgorithmAnalysis/Advanced/Five.lean#L154)<br>[`Five.terminate`](../AlgorithmAnalysis/Advanced/Five.lean#L176) |
| [FIFO relaxation on a positive DAG](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L79)<br>[`QueuePaths.graph`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L27)<br>[`QueuePaths.initial`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L192) | Exact | $r^2+3r+1$ | Arc scans on 2r+2 vertices and 3r+1 positive arcs. | [`QueuePaths.dag`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L38)<br>[`QueuePaths.distinct`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L251)<br>[`QueuePaths.closed`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L263)<br>[`QueuePaths.size`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L62)<br>[`QueuePaths.rounds`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L141)<br>[`QueuePaths.quadratic`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L194)<br>[`QueuePaths.unique`](../AlgorithmAnalysis/Advanced/QueuePaths.lean#L210) |

### Automaton simulation

[Specifications and assumptions](algorithms.md#automaton-simulation)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Regular expression simulation](../AlgorithmAnalysis/Advanced/Regex.lean#L283)<br>[`Regex.states`](../AlgorithmAnalysis/Advanced/Regex.lean#L42)<br>[`Regex.next`](../AlgorithmAnalysis/Advanced/Regex.lean#L48)<br>[`Regex.explore`](../AlgorithmAnalysis/Advanced/Regex.lean#L201) | Upper bound | $3(r+1)(n+1)+1$ | Worklist pops for an input of length n, including pops of previously marked states. | [`Regex.count`](../AlgorithmAnalysis/Advanced/Regex.lean#L56)<br>[`Regex.degree`](../AlgorithmAnalysis/Advanced/Regex.lean#L59)<br>[`Regex.closed`](../AlgorithmAnalysis/Advanced/Regex.lean#L69)<br>[`Regex.push`](../AlgorithmAnalysis/Advanced/Regex.lean#L114)<br>[`Regex.pull`](../AlgorithmAnalysis/Advanced/Regex.lean#L133)<br>[`Regex.language`](../AlgorithmAnalysis/Advanced/Regex.lean#L174)<br>[`Regex.pool_size`](../AlgorithmAnalysis/Advanced/Regex.lean#L182)<br>[`Regex.search`](../AlgorithmAnalysis/Advanced/Regex.lean#L216)<br>[`Regex.simulation`](../AlgorithmAnalysis/Advanced/Regex.lean#L286)<br>[`Regex.compilation`](../AlgorithmAnalysis/Advanced/Regex.lean#L304) |
| [Dense van Emde Boas predecessor](../AlgorithmAnalysis/Advanced/Universe.lean#L39)<br>[`Universe.build`](../AlgorithmAnalysis/Advanced/Universe.lean#L28)<br>[`Universe.space`](../AlgorithmAnalysis/Advanced/Universe.lean#L170) | Exact | $1+\log_2\log_2 U$ | Index records visited in a static predecessor query. | [`Universe.square`](../AlgorithmAnalysis/Advanced/Universe.lean#L14)<br>[`Universe.cutoff`](../AlgorithmAnalysis/Advanced/Universe.lean#L57)<br>[`Universe.from_cluster`](../AlgorithmAnalysis/Advanced/Universe.lean#L66)<br>[`Universe.from_summary`](../AlgorithmAnalysis/Advanced/Universe.lean#L84)<br>[`Universe.correct`](../AlgorithmAnalysis/Advanced/Universe.lean#L130)<br>[`Universe.linear`](../AlgorithmAnalysis/Advanced/Universe.lean#L174)<br>[`Universe.cost`](../AlgorithmAnalysis/Advanced/Universe.lean#L193) |
| [Optimal binary search tree](../AlgorithmAnalysis/Advanced/Knuth.lean#L160)<br>[`Knuth.trials`](../AlgorithmAnalysis/Advanced/Knuth.lean#L195)<br>[`Knuth.build`](../AlgorithmAnalysis/Advanced/Knuth.lean#L44) | Upper bound | $(3n^2-3n+2)/2$ | Candidate roots in a table of all intervals, including n singleton trials. | [`Knuth.rule`](../AlgorithmAnalysis/Advanced/Knuth.lean#L60)<br>[`Knuth.split`](../AlgorithmAnalysis/Advanced/Knuth.lean#L86)<br>[`Knuth.quadrangle`](../AlgorithmAnalysis/Advanced/Knuth.lean#L104)<br>[`Knuth.right`](../AlgorithmAnalysis/Advanced/Knuth.lean#L128)<br>[`Knuth.left`](../AlgorithmAnalysis/Advanced/Knuth.lean#L139)<br>[`Knuth.bounds`](../AlgorithmAnalysis/Advanced/Knuth.lean#L153)<br>[`Knuth.optimal`](../AlgorithmAnalysis/Advanced/Knuth.lean#L164)<br>[`Knuth.telescope`](../AlgorithmAnalysis/Advanced/Knuth.lean#L181)<br>[`Knuth.quadratic`](../AlgorithmAnalysis/Advanced/Knuth.lean#L197) |
| [Exponential weights](../AlgorithmAnalysis/Advanced/Weights.lean#L65)<br>[`Weights.update`](../AlgorithmAnalysis/Advanced/Weights.lean#L27)<br>[`Weights.rate`](../AlgorithmAnalysis/Advanced/Weights.lean#L102) | Correctness only | n/a | Result specification | [`Weights.envelope`](../AlgorithmAnalysis/Advanced/Weights.lean#L17) |
| [Randomized MAX SAT rounding](../AlgorithmAnalysis/Advanced/Rounding.lean#L132)<br>[`Rounding.mass`](../AlgorithmAnalysis/Advanced/Rounding.lean#L18)<br>[`Rounding.sat`](../AlgorithmAnalysis/Advanced/Rounding.lean#L22) | Correctness only | n/a | Result specification | [`Rounding.total`](../AlgorithmAnalysis/Advanced/Rounding.lean#L25) |
| [Shifting unit squares](../AlgorithmAnalysis/Advanced/Shifts.lean#L94)<br>[`Shifts.choices`](../AlgorithmAnalysis/Advanced/Shifts.lean#L119)<br>[`Shifts.part`](../AlgorithmAnalysis/Advanced/Shifts.lean#L145) | Upper bound | $(k^2+1)(m+1)^{k^2}$ | Candidate subsets per occupied cell containing m points for each shift. | [`Shifts.apart`](../AlgorithmAnalysis/Advanced/Shifts.lean#L36)<br>[`Shifts.small`](../AlgorithmAnalysis/Advanced/Shifts.lean#L51)<br>[`Shifts.once`](../AlgorithmAnalysis/Advanced/Shifts.lean#L79)<br>[`Shifts.average`](../AlgorithmAnalysis/Advanced/Shifts.lean#L96)<br>[`Shifts.candidates`](../AlgorithmAnalysis/Advanced/Shifts.lean#L122)<br>[`Shifts.local_best`](../AlgorithmAnalysis/Advanced/Shifts.lean#L131)<br>[`Shifts.fixed`](../AlgorithmAnalysis/Advanced/Shifts.lean#L147)<br>[`Shifts.approximation`](../AlgorithmAnalysis/Advanced/Shifts.lean#L196) |
| [Irrational Ford Fulkerson](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L139)<br>[`InfiniteFlow.send`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L67)<br>[`InfiniteFlow.bottle`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L73) | Correctness only | n/a | Result specification | [`InfiniteFlow.irr`](../AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L22) |
| [Queued Kahn sorting](../AlgorithmAnalysis/Advanced/Indegree.lean#L164)<br>[`Indegree.release`](../AlgorithmAnalysis/Advanced/Indegree.lean#L32)<br>[`Indegree.inc`](../AlgorithmAnalysis/Advanced/Indegree.lean#L16)<br>[`Indegree.drain`](../AlgorithmAnalysis/Advanced/Indegree.lean#L83) | Upper bound | $4V+2E$ | Counter initialization, initial tests, increments, decrements and FIFO pushes and pops with indexed indegrees. | [`Indegree.counts`](../AlgorithmAnalysis/Advanced/Indegree.lean#L20)<br>[`Indegree.release_spec`](../AlgorithmAnalysis/Advanced/Indegree.lean#L40)<br>[`Indegree.zero`](../AlgorithmAnalysis/Advanced/Indegree.lean#L93)<br>[`Indegree.run`](../AlgorithmAnalysis/Advanced/Indegree.lean#L97)<br>[`Indegree.linear`](../AlgorithmAnalysis/Advanced/Indegree.lean#L171) |
| [Shortest residual augmentation](../AlgorithmAnalysis/Advanced/Augment.lean#L79)<br>[`Augment.increaseBy`](../AlgorithmAnalysis/Advanced/Augment.lean#L80)<br>[`Augment.applyPath`](../AlgorithmAnalysis/Advanced/Augment.lean#L26) | Correctness only | n/a | Result specification | [`Augment.compute`](../AlgorithmAnalysis/Advanced/Augment.lean#L34) |
| [Indexed Edmonds Karp](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L128)<br>[`SparseFlow.row`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L16)<br>[`SparseFlow.live`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L19)<br>[`SparseFlow.parent`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L22)<br>[`SparseFlow.pass`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L87)<br>[`SparseFlow.meter`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L109) | Upper bound | $55VE^2$ | Vertex sweeps, arc scans, BFS queue events, reached arcs and path passes for V at most 2E with E oriented support entries. | [`SparseFlow.supported`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L25)<br>[`SparseFlow.live_eq`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L36)<br>[`SparseFlow.parent_eq`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L47)<br>[`SparseFlow.entries`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L58)<br>[`SparseFlow.arcs_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L71)<br>[`SparseFlow.pass_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L92)<br>[`SparseFlow.meter_le`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L113)<br>[`SparseFlow.adaptive`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L132)<br>[`SparseFlow.active_bound`](../AlgorithmAnalysis/Advanced/SparseFlow.lean#L148) |
| [Exact alias sampling](../AlgorithmAnalysis/Advanced/Alias.lean#L221)<br>[`Alias.partition`](../AlgorithmAnalysis/Advanced/Alias.lean#L154)<br>[`Alias.fill`](../AlgorithmAnalysis/Advanced/Alias.lean#L88)<br>[`Alias.build`](../AlgorithmAnalysis/Advanced/Alias.lean#L190)<br>[`Alias.pick`](../AlgorithmAnalysis/Advanced/Alias.lean#L27)<br>[`Alias.draw`](../AlgorithmAnalysis/Advanced/Alias.lean#L205)<br>[`Alias.work`](../AlgorithmAnalysis/Advanced/Alias.lean#L235) | Upper bound | $6n-1$ | Sum, scaling, partition, column emissions, residual insertions and array conversion on n input entries for n positive, allowing zero weights. | [`Alias.split_hits`](../AlgorithmAnalysis/Advanced/Alias.lean#L32)<br>[`Alias.fill_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L98)<br>[`Alias.partition_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L160)<br>[`Alias.scale_spec`](../AlgorithmAnalysis/Advanced/Alias.lean#L181)<br>[`Alias.exact_mass`](../AlgorithmAnalysis/Advanced/Alias.lean#L194)<br>[`Alias.lookup`](../AlgorithmAnalysis/Advanced/Alias.lean#L207)<br>[`Alias.distribution`](../AlgorithmAnalysis/Advanced/Alias.lean#L225)<br>[`Alias.linear`](../AlgorithmAnalysis/Advanced/Alias.lean#L238) |
| [Uniform Quickselect tails](../AlgorithmAnalysis/Advanced/QuickTail.lean#L19)<br>[`QuickTail.child`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L14)<br>[`QuickTail.tail`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L131) | Upper bound | $4n$ | Expected comparisons on distinct keys for every rank under independent uniform pivot choices. | [`QuickTail.next`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L26)<br>[`QuickTail.shrink`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L39)<br>[`QuickTail.expected`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L64)<br>[`QuickTail.floor_law`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L84)<br>[`QuickTail.streak`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L97)<br>[`QuickTail.median`](../AlgorithmAnalysis/Advanced/QuickTail.lean#L135) |
| [Indexed binary clauses](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L130)<br>[`ImplicationIndex.load`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L14)<br>[`ImplicationIndex.keys`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L108)<br>[`ImplicationIndex.charge`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L193) | Upper bound | $23n+13m$ | Reserved indexed work for n variables and m clauses including clause and arc operations, both traversals, component keys, conflict checks and output. | [`ImplicationIndex.entries`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L18)<br>[`ImplicationIndex.size`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L28)<br>[`ImplicationIndex.two`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L47)<br>[`ImplicationIndex.mem`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L52)<br>[`ImplicationIndex.paths`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L80)<br>[`ImplicationIndex.index`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L96)<br>[`ImplicationIndex.keys_eq`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L116)<br>[`ImplicationIndex.answer`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L148)<br>[`ImplicationIndex.linear`](../AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L201) |
| [Doubling a metric spanning tree](../AlgorithmAnalysis/Advanced/MetricTours.lean#L190)<br>[`MetricTours.detour`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L132)<br>[`MetricTours.doubled`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L165)<br>[`MetricTours.shortcut`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L119) | Correctness only | n/a | Result specification | [`MetricTours.tree_bound`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L63) |
| [Christofides tour guarantee](../AlgorithmAnalysis/Advanced/MetricTours.lean#L119)<br>[`MetricTours.odd`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L203)<br>[`MetricTours.pairs`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L210)<br>[`MetricTours.MinimumMatching`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L207)<br>[`MetricTours.Circuit`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L280) | Correctness only | n/a | Result specification | [`MetricTours.cycle_cut`](../AlgorithmAnalysis/Advanced/MetricTours.lean#L107) |
| [Klee Minty simplex path](../AlgorithmAnalysis/Advanced/PivotCube.lean#L199)<br>[`PivotCube.value`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L18)<br>[`PivotCube.pick`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L77)<br>[`PivotCube.left`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L84)<br>[`PivotCube.trace`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L165) | Exact | $2^d$ | Distinct bases on the full path in dimension d, excluding arithmetic bit costs. | [`PivotCube.box`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L24)<br>[`PivotCube.positive`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L32)<br>[`PivotCube.moved`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L45)<br>[`PivotCube.segment`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L58)<br>[`PivotCube.complement`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L88)<br>[`PivotCube.terminal`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L98)<br>[`PivotCube.dantzig`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L116)<br>[`PivotCube.gain`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L158)<br>[`PivotCube.run`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L172)<br>[`PivotCube.exponential`](../AlgorithmAnalysis/Advanced/PivotCube.lean#L201) |
| [Fractional cascading](../AlgorithmAnalysis/Advanced/Cascade.lean#L252)<br>[`Cascade.build`](../AlgorithmAnalysis/Advanced/Cascade.lean#L129)<br>[`Cascade.follow`](../AlgorithmAnalysis/Advanced/Cascade.lean#L168)<br>[`Cascade.level`](../AlgorithmAnalysis/Advanced/Cascade.lean#L124)<br>[`Cascade.link`](../AlgorithmAnalysis/Advanced/Cascade.lean#L158)<br>[`Cascade.words`](../AlgorithmAnalysis/Advanced/Cascade.lean#L215) | Upper bound | $\lceil\log_2(N+1)\rceil+\max(0,k-1)$ | Key comparisons for k catalogs with N entries in total. | [`Cascade.half`](../AlgorithmAnalysis/Advanced/Cascade.lean#L18)<br>[`Cascade.gap`](../AlgorithmAnalysis/Advanced/Cascade.lean#L24)<br>[`Cascade.below`](../AlgorithmAnalysis/Advanced/Cascade.lean#L49)<br>[`Cascade.bridge`](../AlgorithmAnalysis/Advanced/Cascade.lean#L85)<br>[`Cascade.adjust`](../AlgorithmAnalysis/Advanced/Cascade.lean#L143)<br>[`Cascade.links`](../AlgorithmAnalysis/Advanced/Cascade.lean#L160)<br>[`Cascade.all_ranks`](../AlgorithmAnalysis/Advanced/Cascade.lean#L174)<br>[`Cascade.binary`](../AlgorithmAnalysis/Advanced/Cascade.lean#L188)<br>[`Cascade.space`](../AlgorithmAnalysis/Advanced/Cascade.lean#L217)<br>[`Cascade.storage`](../AlgorithmAnalysis/Advanced/Cascade.lean#L238)<br>[`Cascade.search`](../AlgorithmAnalysis/Advanced/Cascade.lean#L256) |
| [Path and cycle decomposition](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L204)<br>[`FlowPieces.part`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L128)<br>[`FlowPieces.support`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L115)<br>[`FlowPieces.length`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L206) | Upper bound | $E$ | Terms for E initially positive arcs. Their total encoded arc count is at most V times the number of terms. | [`FlowPieces.suffix`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L47)<br>[`FlowPieces.balance`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L62)<br>[`FlowPieces.extend`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L88)<br>[`FlowPieces.find`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L117)<br>[`FlowPieces.divergence`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L130)<br>[`FlowPieces.remove`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L158)<br>[`FlowPieces.lift`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L195)<br>[`FlowPieces.decompose`](../AlgorithmAnalysis/Advanced/FlowPieces.lean#L208) |
| [Treap insertion](../AlgorithmAnalysis/Advanced/Treap.lean#L46)<br>[`Treap.records`](../AlgorithmAnalysis/Advanced/Treap.lean#L52)<br>[`Treap.both`](../AlgorithmAnalysis/Advanced/Treap.lean#L87)<br>[`Treap.mean`](../AlgorithmAnalysis/Advanced/Treap.lean#L126) | Exact | $2-1/(L+1)-1/(R+1)$ | Mean rotations for insertion of a fixed new key under a uniform random permutation of all priorities. | [`Treap.exists_path`](../AlgorithmAnalysis/Advanced/Treap.lean#L26)<br>[`Treap.prune`](../AlgorithmAnalysis/Advanced/Treap.lean#L56)<br>[`Treap.account`](../AlgorithmAnalysis/Advanced/Treap.lean#L90)<br>[`Treap.uniform`](../AlgorithmAnalysis/Advanced/Treap.lean#L133)<br>[`Treap.record_mean`](../AlgorithmAnalysis/Advanced/Treap.lean#L146)<br>[`Treap.exact`](../AlgorithmAnalysis/Advanced/Treap.lean#L162) |
| [Capped skip lists](../AlgorithmAnalysis/Advanced/Skip.lean#L50)<br>[`Skip.row`](../AlgorithmAnalysis/Advanced/Skip.lean#L14)<br>[`Skip.toss`](../AlgorithmAnalysis/Advanced/Skip.lean#L20)<br>[`Skip.run`](../AlgorithmAnalysis/Advanced/Skip.lean#L96)<br>[`Skip.fair`](../AlgorithmAnalysis/Advanced/Skip.lean#L145) | Upper bound | $2\lceil\log_2 n\rceil+1$ | Expected horizontal and vertical moves at the ceiling-log cap, with at most 3n+1 expected forward slots including sentinels. | [`Skip.realize`](../AlgorithmAnalysis/Advanced/Skip.lean#L151)<br>[`Skip.affine`](../AlgorithmAnalysis/Advanced/Skip.lean#L33)<br>[`Skip.moves`](../AlgorithmAnalysis/Advanced/Skip.lean#L56)<br>[`Skip.links`](../AlgorithmAnalysis/Advanced/Skip.lean#L76)<br>[`Skip.disjoint`](../AlgorithmAnalysis/Advanced/Skip.lean#L102)<br>[`Skip.worst`](../AlgorithmAnalysis/Advanced/Skip.lean#L110)<br>[`Skip.capped`](../AlgorithmAnalysis/Advanced/Skip.lean#L125) |
| [Floyd Warshall loop orders](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L82)<br>[`LoopOrder.state`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L78)<br>[`LoopOrder.update`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L54)<br>[`LoopOrder.twice`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L219)<br>[`LoopOrder.thrice`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L220) | Exact | $n^3$ | In-place cell relaxations per complete pass in the specified loop order. | [`LoopOrder.span`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L33)<br>[`LoopOrder.locate`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L84)<br>[`LoopOrder.sound`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L159)<br>[`LoopOrder.ikj`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L183)<br>[`LoopOrder.ijk`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L196)<br>[`LoopOrder.exact`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L222)<br>[`LoopOrder.release_pass`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L272)<br>[`LoopOrder.two_needed`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L310)<br>[`LoopOrder.three_needed`](../AlgorithmAnalysis/Advanced/LoopOrder.lean#L321) |
| [A star with reopening](../AlgorithmAnalysis/Advanced/Reopening.lean#L27)<br>[`Reopening.initial`](../AlgorithmAnalysis/Advanced/Reopening.lean#L263)<br>[`Reopening.key`](../AlgorithmAnalysis/Advanced/Reopening.lean#L107)<br>[`Reopening.h`](../AlgorithmAnalysis/Advanced/Reopening.lean#L33)<br>[`Reopening.delay`](../AlgorithmAnalysis/Advanced/Reopening.lean#L21)<br>[`Reopening.work`](../AlgorithmAnalysis/Advanced/Reopening.lean#L164) | Exact | $3\cdot2^n-2$ | Non-goal expansions before the goal is selected with its optimal label. | [`Reopening.optimal`](../AlgorithmAnalysis/Advanced/Reopening.lean#L47)<br>[`Reopening.admissible`](../AlgorithmAnalysis/Advanced/Reopening.lean#L90)<br>[`Reopening.normalize`](../AlgorithmAnalysis/Advanced/Reopening.lean#L112)<br>[`Reopening.expand`](../AlgorithmAnalysis/Advanced/Reopening.lean#L168)<br>[`Reopening.size`](../AlgorithmAnalysis/Advanced/Reopening.lean#L274)<br>[`Reopening.count`](../AlgorithmAnalysis/Advanced/Reopening.lean#L265)<br>[`Reopening.exponential`](../AlgorithmAnalysis/Advanced/Reopening.lean#L290)<br>[`Reopening.inconsistent`](../AlgorithmAnalysis/Advanced/Reopening.lean#L303)<br>[`Reopening.scale`](../AlgorithmAnalysis/Advanced/Reopening.lean#L312) |
| [Eager scapegoat rebuilding](../AlgorithmAnalysis/Advanced/Rebuild.lean#L195)<br>[`Rebuild.fix`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L77)<br>[`Rebuild.pop`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L102)<br>[`Rebuild.potential`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L23)<br>[`Rebuild.bank`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L22) | Amortized bound | $21\lceil\log_2(n+1)\rceil+1$ | Node visits, inorder entries and new median nodes per insertion or deletion on n keys under the stated indexed cost model. | [`Rebuild.funded`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L30)<br>[`Rebuild.balanced`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L33)<br>[`Rebuild.height_bound`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L55)<br>[`Rebuild.restore`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L83)<br>[`Rebuild.pops`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L109)<br>[`Rebuild.remove_spec`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L151)<br>[`Rebuild.amortized`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L238)<br>[`Rebuild.update`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L287)<br>[`Rebuild.lookup`](../AlgorithmAnalysis/Advanced/Rebuild.lean#L306) |
| [Generic push and relabel](../AlgorithmAnalysis/Advanced/Discharge.lean#L34)<br>[`Discharge.raiseTo`](../AlgorithmAnalysis/Advanced/Discharge.lean#L159)<br>[`Discharge.sendTo`](../AlgorithmAnalysis/Advanced/Discharge.lean#L219)<br>[`Discharge.degree`](../AlgorithmAnalysis/Advanced/Discharge.lean#L249)<br>[`Discharge.bank`](../AlgorithmAnalysis/Advanced/Discharge.lean#L274)<br>[`Discharge.potential`](../AlgorithmAnalysis/Advanced/Discharge.lean#L333)<br>[`Discharge.budget`](../AlgorithmAnalysis/Advanced/Discharge.lean#L447) | Upper bound | $(2n+1)(8n+1)E$ | Pushes plus degree scans at relabels, excluding an initial E slots and O(n+E) setup. This uses cached excess, an active list and current arcs. | [`Discharge.init`](../AlgorithmAnalysis/Advanced/Discharge.lean#L38)<br>[`Discharge.sealed_cut`](../AlgorithmAnalysis/Advanced/Discharge.lean#L76)<br>[`Discharge.low`](../AlgorithmAnalysis/Advanced/Discharge.lean#L122)<br>[`Discharge.relabel`](../AlgorithmAnalysis/Advanced/Discharge.lean#L165)<br>[`Discharge.send_valid`](../AlgorithmAnalysis/Advanced/Discharge.lean#L222)<br>[`Discharge.terminal`](../AlgorithmAnalysis/Advanced/Discharge.lean#L141)<br>[`Discharge.cursor`](../AlgorithmAnalysis/Advanced/Discharge.lean#L407)<br>[`Discharge.progress`](../AlgorithmAnalysis/Advanced/Discharge.lean#L393)<br>[`Discharge.account`](../AlgorithmAnalysis/Advanced/Discharge.lean#L434)<br>[`Discharge.bounds`](../AlgorithmAnalysis/Advanced/Discharge.lean#L449)<br>[`Discharge.finish`](../AlgorithmAnalysis/Advanced/Discharge.lean#L469) |
| [All pairs cut values](../AlgorithmAnalysis/Advanced/CutValues.lean#L253)<br>[`CutValues.build`](../AlgorithmAnalysis/Advanced/CutValues.lean#L132)<br>[`CutValues.links`](../AlgorithmAnalysis/Advanced/CutValues.lean#L142)<br>[`CutValues.query`](../AlgorithmAnalysis/Advanced/CutValues.lean#L111) | Exact | $n-1$ | Verified Edmonds–Karp calls and tree links, with at most (n−1)(n−2) additional partition probes. Each link weight is read from a cut sum. | [`CutValues.submod`](../AlgorithmAnalysis/Advanced/CutValues.lean#L27)<br>[`CutValues.optimum`](../AlgorithmAnalysis/Advanced/CutValues.lean#L53)<br>[`CutValues.uncross`](../AlgorithmAnalysis/Advanced/CutValues.lean#L68)<br>[`CutValues.crossing`](../AlgorithmAnalysis/Advanced/CutValues.lean#L86)<br>[`CutValues.split_spec`](../AlgorithmAnalysis/Advanced/CutValues.lean#L157)<br>[`CutValues.construction`](../AlgorithmAnalysis/Advanced/CutValues.lean#L229)<br>[`CutValues.all_pairs`](../AlgorithmAnalysis/Advanced/CutValues.lean#L255) |
| [Distinct count by bottom k](../AlgorithmAnalysis/Advanced/Bottom.lean#L298)<br>[`Bottom.scan`](../AlgorithmAnalysis/Advanced/Bottom.lean#L252)<br>[`Bottom.keep`](../AlgorithmAnalysis/Advanced/Bottom.lean#L173)<br>[`Bottom.estimate`](../AlgorithmAnalysis/Advanced/Bottom.lean#L118)<br>[`Bottom.tail`](../AlgorithmAnalysis/Advanced/Bottom.lean#L19)<br>[`Bottom.density`](../AlgorithmAnalysis/Advanced/Bottom.lean#L54) | Exact | $\min(k,N)$ | Hash values retained after processing a prefix with N distinct hashes. | [`Bottom.size`](../AlgorithmAnalysis/Advanced/Bottom.lean#L175)<br>[`Bottom.update`](../AlgorithmAnalysis/Advanced/Bottom.lean#L224)<br>[`Bottom.stream`](../AlgorithmAnalysis/Advanced/Bottom.lean#L266)<br>[`Bottom.threshold`](../AlgorithmAnalysis/Advanced/Bottom.lean#L273)<br>[`Bottom.exact_small`](../AlgorithmAnalysis/Advanced/Bottom.lean#L304)<br>[`Bottom.derivative`](../AlgorithmAnalysis/Advanced/Bottom.lean#L56)<br>[`Bottom.normal`](../AlgorithmAnalysis/Advanced/Bottom.lean#L100)<br>[`Bottom.mean`](../AlgorithmAnalysis/Advanced/Bottom.lean#L126)<br>[`Bottom.second`](../AlgorithmAnalysis/Advanced/Bottom.lean#L136)<br>[`Bottom.variance`](../AlgorithmAnalysis/Advanced/Bottom.lean#L155) |
| [Dinic with current arcs](../AlgorithmAnalysis/Advanced/Blocking.lean#L291)<br>[`Blocking.openEdges`](../AlgorithmAnalysis/Advanced/Blocking.lean#L24)<br>[`Blocking.perPhase`](../AlgorithmAnalysis/Advanced/Blocking.lean#L245) | Upper bound | $n(n+E)+(n-1)((2n+4)E+1)$ | At most n−1 successful phases. DFS descent, return and stopping events plus n+E per adjacency BFS including the final cut search. | [`Blocking.preserve`](../AlgorithmAnalysis/Advanced/Blocking.lean#L69)<br>[`Blocking.search`](../AlgorithmAnalysis/Advanced/Blocking.lean#L78)<br>[`Blocking.possible`](../AlgorithmAnalysis/Advanced/Blocking.lean#L110)<br>[`Blocking.progress`](../AlgorithmAnalysis/Advanced/Blocking.lean#L167)<br>[`Blocking.block_exists`](../AlgorithmAnalysis/Advanced/Blocking.lean#L195)<br>[`Blocking.blocking`](../AlgorithmAnalysis/Advanced/Blocking.lean#L208)<br>[`Blocking.tied`](../AlgorithmAnalysis/Advanced/Blocking.lean#L227)<br>[`Blocking.increase`](../AlgorithmAnalysis/Advanced/Blocking.lean#L247)<br>[`Blocking.complete`](../AlgorithmAnalysis/Advanced/Blocking.lean#L270)<br>[`Blocking.dinic`](../AlgorithmAnalysis/Advanced/Blocking.lean#L293) |
| [Hirschberg reconstruction](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L165)<br>[`Hirschberg.divide`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L103)<br>[`Hirschberg.rule`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L34)<br>[`Hirschberg.best`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L84) | Upper bound | $4mn$ | Interior cell evaluations and crossing comparisons on strings of lengths m and n. | [`Grid.table_spec`](../AlgorithmAnalysis/DynamicProgramming/Grid.lean#L70)<br>[`Hirschberg.scores`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L67)<br>[`Hirschberg.lookup`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L76)<br>[`Hirschberg.argmax`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L88)<br>[`Hirschberg.crossing`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L112)<br>[`Hirschberg.combine`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L147)<br>[`Hirschberg.area`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L182)<br>[`Hirschberg.reconstruct`](../AlgorithmAnalysis/Advanced/Hirschberg.lean#L244) |
| [Hyperplane rounding](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L173)<br>[`Hyperplane.weight`](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L131)<br>[`Hyperplane.objective`](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L156)<br>[`Hyperplane.relaxation`](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L128)<br>[`Hyperplane.UniformPlane`](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L103) | Correctness only | n/a | Result specification | [`Hyperplane.numeric`](../AlgorithmAnalysis/Advanced/Hyperplane.lean#L21) |
| [Central cut ellipsoids](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L193)<br>[`Ellipsoid.ball`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L46)<br>[`Ellipsoid.region`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L44)<br>[`Ellipsoid.update`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L110)<br>[`Ellipsoid.factor`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L71)<br>[`Ellipsoid.limit`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L222)<br>[`Ellipsoid.budget`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L248) | Upper bound | $1+\lfloor 2n(n+1)\log(R/r)\rfloor$ | Separation queries. The logarithm is natural. Coordinate changes, rational rounding and oracle internals are outside this iteration count. | [`Ellipsoid.enclosure`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L173)<br>[`Ellipsoid.determinant`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L113)<br>[`Ellipsoid.contraction`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L117)<br>[`Ellipsoid.log_bound`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L82)<br>[`Ellipsoid.trace`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L200)<br>[`Ellipsoid.iterations`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L224)<br>[`Ellipsoid.failure`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L237)<br>[`Ellipsoid.feasible`](../AlgorithmAnalysis/Advanced/Ellipsoid.lean#L250) |
| [Random sign projection](../AlgorithmAnalysis/Advanced/Projection.lean#L122)<br>[`Projection.law`](../AlgorithmAnalysis/Advanced/Projection.lean#L120)<br>[`Projection.error`](../AlgorithmAnalysis/Advanced/Projection.lean#L176)<br>[`Projection.dimension`](../AlgorithmAnalysis/Advanced/Projection.lean#L274)<br>[`Projection.failure`](../AlgorithmAnalysis/Advanced/Projection.lean#L223) | Upper bound | $\max(1,\lceil 8\log(n(n-1)/\delta)/\varepsilon^2\rceil)$ | Sufficient output dimension k. A dense application uses k length-d dot products and k normalizations per d-dimensional point. | [`Projection.difference`](../AlgorithmAnalysis/Advanced/Projection.lean#L124)<br>[`Projection.length`](../AlgorithmAnalysis/Advanced/Projection.lean#L129)<br>[`Projection.two`](../AlgorithmAnalysis/Advanced/Projection.lean#L72)<br>[`Projection.shrink`](../AlgorithmAnalysis/Advanced/Projection.lean#L84)<br>[`Projection.row`](../AlgorithmAnalysis/Advanced/Projection.lean#L99)<br>[`Projection.matrix`](../AlgorithmAnalysis/Advanced/Projection.lean#L141)<br>[`Projection.fixed`](../AlgorithmAnalysis/Advanced/Projection.lean#L179)<br>[`Projection.simultaneous`](../AlgorithmAnalysis/Advanced/Projection.lean#L261)<br>[`Projection.jl`](../AlgorithmAnalysis/Advanced/Projection.lean#L277) |
| [Randomized incremental linear optimization](../AlgorithmAnalysis/Advanced/Incremental.lean#L144)<br>[`Incremental.tests`](../AlgorithmAnalysis/Advanced/Incremental.lean#L279)<br>[`Incremental.rank`](../AlgorithmAnalysis/Advanced/Incremental.lean#L47)<br>[`Incremental.coefficient`](../AlgorithmAnalysis/Advanced/Incremental.lean#L288)<br>[`Incremental.linear`](../AlgorithmAnalysis/Advanced/Incremental.lean#L429)<br>[`Incremental.linearBase`](../AlgorithmAnalysis/Advanced/Incremental.lean#L481) | Upper bound | $n C_d,\quad C_0=1,\quad C_{d+1}=1+(d+1)C_d$ | Expected variable constraint tests under uniform deletion and fresh recursive choices. Fixed-dimensional base minimizations and sampling are separate. | [`Incremental.segment`](../AlgorithmAnalysis/Advanced/Incremental.lean#L69)<br>[`Incremental.force`](../AlgorithmAnalysis/Advanced/Incremental.lean#L104)<br>[`Incremental.drop`](../AlgorithmAnalysis/Advanced/Incremental.lean#L118)<br>[`Incremental.optimal`](../AlgorithmAnalysis/Advanced/Incremental.lean#L155)<br>[`Incremental.independent`](../AlgorithmAnalysis/Advanced/Incremental.lean#L180)<br>[`Incremental.extreme`](../AlgorithmAnalysis/Advanced/Incremental.lean#L213)<br>[`Incremental.expected`](../AlgorithmAnalysis/Advanced/Incremental.lean#L307)<br>[`Incremental.select`](../AlgorithmAnalysis/Advanced/Incremental.lean#L443)<br>[`Incremental.lp`](../AlgorithmAnalysis/Advanced/Incremental.lean#L501) |
| [Minimum enclosing disk](../AlgorithmAnalysis/Advanced/Disk.lean#L149)<br>[`Disk.disks`](../AlgorithmAnalysis/Advanced/Disk.lean#L79)<br>[`Disk.plane`](../AlgorithmAnalysis/Advanced/Disk.lean#L23)<br>[`Disk.radius2`](../AlgorithmAnalysis/Advanced/Disk.lean#L21)<br>[`Disk.primitive`](../AlgorithmAnalysis/Advanced/Disk.lean#L147) | Upper bound | $16(n-1)$ | Expected containment tests for n positive inputs, with uniform deletion. A binary recursion uses at most one more base call than internal tests. | [`Disk.pack_eq`](../AlgorithmAnalysis/Advanced/Disk.lean#L31)<br>[`Disk.contains`](../AlgorithmAnalysis/Advanced/Disk.lean#L36)<br>[`Disk.identity`](../AlgorithmAnalysis/Advanced/Disk.lean#L48)<br>[`Disk.strict`](../AlgorithmAnalysis/Advanced/Disk.lean#L54)<br>[`Disk.bounded`](../AlgorithmAnalysis/Advanced/Disk.lean#L83)<br>[`Disk.base_min`](../AlgorithmAnalysis/Advanced/Disk.lean#L108)<br>[`Disk.small`](../AlgorithmAnalysis/Advanced/Disk.lean#L171)<br>[`Disk.enclosing`](../AlgorithmAnalysis/Advanced/Disk.lean#L177) |
| [AVL rotations under mixed edits](../AlgorithmAnalysis/Advanced/AVL.lean#L96)<br>[`AVL.fix`](../AlgorithmAnalysis/Advanced/AVL.lean#L59)<br>[`AVL.bank`](../AlgorithmAnalysis/Advanced/AVL.lean#L23)<br>[`AVL.put`](../AlgorithmAnalysis/Advanced/Alternating.lean#L11)<br>[`AVL.perfect`](../AlgorithmAnalysis/Advanced/Alternating.lean#L37) | Upper bound | $3n-2h$ | Rotations to delete all nodes from an AVL tree of initial height h, in any order. | [`AVL.repair`](../AlgorithmAnalysis/Advanced/AVL.lean#L71)<br>[`AVL.charge`](../AlgorithmAnalysis/Advanced/AVL.lean#L103)<br>[`AVL.total`](../AlgorithmAnalysis/Advanced/AVL.lean#L130)<br>[`AVL.all_deleted`](../AlgorithmAnalysis/Advanced/AVL.lean#L139)<br>[`AVL.offset`](../AlgorithmAnalysis/Advanced/Alternating.lean#L20)<br>[`AVL.valid`](../AlgorithmAnalysis/Advanced/Alternating.lean#L59)<br>[`AVL.logs`](../AlgorithmAnalysis/Advanced/Alternating.lean#L67)<br>[`AVL.cycle`](../AlgorithmAnalysis/Advanced/Alternating.lean#L81)<br>[`AVL.again`](../AlgorithmAnalysis/Advanced/Alternating.lean#L124)<br>[`AVL.repeated`](../AlgorithmAnalysis/Advanced/Alternating.lean#L134) |
| [Failure links and shared outputs](../AlgorithmAnalysis/Advanced/Aho.lean#L227)<br>[`Aho.fill`](../AlgorithmAnalysis/Advanced/Aho.lean#L141)<br>[`Aho.table`](../AlgorithmAnalysis/Advanced/Aho.lean#L184)<br>[`Aho.go`](../AlgorithmAnalysis/Advanced/Aho.lean#L204)<br>[`Aho.work`](../AlgorithmAnalysis/Advanced/Aho.lean#L264) | Upper bound | $3n+1+z$ | Sparse scanning uses at most 2n child probes, n+1 boundary visits and z reports. Insertion also visits every pattern record, including empty records. | [`Aho.trie_size`](../AlgorithmAnalysis/Advanced/Aho.lean#L25)<br>[`Aho.best`](../AlgorithmAnalysis/Advanced/Aho.lean#L47)<br>[`Aho.transition`](../AlgorithmAnalysis/Advanced/Aho.lean#L72)<br>[`Aho.reports`](../AlgorithmAnalysis/Advanced/Aho.lean#L102)<br>[`Aho.row`](../AlgorithmAnalysis/Advanced/Aho.lean#L149)<br>[`Aho.built`](../AlgorithmAnalysis/Advanced/Aho.lean#L188)<br>[`Aho.setup`](../AlgorithmAnalysis/Advanced/Aho.lean#L199)<br>[`Aho.cost`](../AlgorithmAnalysis/Advanced/Aho.lean#L212)<br>[`Aho.probes`](../AlgorithmAnalysis/Advanced/Aho.lean#L234)<br>[`Aho.positions`](../AlgorithmAnalysis/Advanced/Aho.lean#L243)<br>[`Aho.search`](../AlgorithmAnalysis/Advanced/Aho.lean#L254)<br>[`Aho.linear`](../AlgorithmAnalysis/Advanced/Aho.lean#L267) |

### Ordered shortest paths

[Specifications and assumptions](algorithms.md#ordered-shortest-paths)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Johnson with a tournament priority queue](../AlgorithmAnalysis/Advanced/Ordered.lean#L238)<br>[`Ordered.oneRow`](../AlgorithmAnalysis/Advanced/Ordered.lean#L221)<br>[`Ordered.solve`](../AlgorithmAnalysis/Advanced/Ordered.lean#L194)<br>[`Ordered.send`](../AlgorithmAnalysis/Advanced/Ordered.lean#L143)<br>[`Ordered.pop`](../AlgorithmAnalysis/Advanced/Ordered.lean#L131)<br>[`Ordered.write`](../AlgorithmAnalysis/Advanced/Ordered.lean#L107) | Exact | $n(2^h-1+(n+m)h)$ | Tournament combines on success for h = ceil(log₂ n), including n builds, n² deletions and nm arc updates. Add (n−1)m potential relaxations and m feasibility checks, also on rejection, when no tournament runs. Adjacency lists and indexed array accesses are assumed. | [`Ordered.winner`](../AlgorithmAnalysis/Advanced/Ordered.lean#L40)<br>[`Ordered.smallest`](../AlgorithmAnalysis/Advanced/Ordered.lean#L80)<br>[`Ordered.replacement`](../AlgorithmAnalysis/Advanced/Ordered.lean#L111)<br>[`Ordered.settled`](../AlgorithmAnalysis/Advanced/Ordered.lean#L172)<br>[`Ordered.padded`](../AlgorithmAnalysis/Advanced/Ordered.lean#L201)<br>[`Ordered.single`](../AlgorithmAnalysis/Advanced/Ordered.lean#L212)<br>[`Ordered.reduced`](../AlgorithmAnalysis/Advanced/Ordered.lean#L225)<br>[`Ordered.matrix`](../AlgorithmAnalysis/Advanced/Ordered.lean#L233)<br>[`Ordered.exact`](../AlgorithmAnalysis/Advanced/Ordered.lean#L244)<br>[`Ordered.success`](../AlgorithmAnalysis/Advanced/Ordered.lean#L255)<br>[`Ordered.negative`](../AlgorithmAnalysis/Advanced/Ordered.lean#L259) |

### Monotone matrix search

[Specifications and assumptions](algorithms.md#monotone-matrix-search)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [SMAWK row minima](../AlgorithmAnalysis/Advanced/Smawk.lean#L223)<br>[`Smawk.thin`](../AlgorithmAnalysis/Advanced/Smawk.lean#L139)<br>[`Smawk.push`](../AlgorithmAnalysis/Advanced/Smawk.lean#L35)<br>[`Smawk.join`](../AlgorithmAnalysis/Advanced/Smawk.lean#L200)<br>[`Smawk.window`](../AlgorithmAnalysis/Advanced/Smawk.lean#L160)<br>[`Smawk.reads`](../AlgorithmAnalysis/Advanced/Smawk.lean#L165) | Upper bound | $4c+7r$ | Oracle reads. Each implicit entry incurs its own evaluation cost. This excludes set and list bookkeeping. | [`Smawk.insert`](../AlgorithmAnalysis/Advanced/Smawk.lean#L54)<br>[`Smawk.reduce`](../AlgorithmAnalysis/Advanced/Smawk.lean#L106)<br>[`Smawk.eliminated`](../AlgorithmAnalysis/Advanced/Smawk.lean#L143)<br>[`Smawk.adjacent`](../AlgorithmAnalysis/Advanced/Smawk.lean#L169)<br>[`Smawk.sweep`](../AlgorithmAnalysis/Advanced/Smawk.lean#L184)<br>[`Smawk.interpolate`](../AlgorithmAnalysis/Advanced/Smawk.lean#L203)<br>[`Smawk.linear`](../AlgorithmAnalysis/Advanced/Smawk.lean#L232)<br>[`Smawk.leftmost`](../AlgorithmAnalysis/Advanced/Smawk.lean#L250) |
| [Maximum perimeter in convex order](../AlgorithmAnalysis/Advanced/Polygon.lean#L112)<br>[`Polygon.entry`](../AlgorithmAnalysis/Advanced/Polygon.lean#L31)<br>[`Polygon.stage`](../AlgorithmAnalysis/Advanced/Polygon.lean#L58)<br>[`Polygon.tests`](../AlgorithmAnalysis/Advanced/Polygon.lean#L136) | Upper bound | $(11k+1)n^2$ | Transition evaluations across all starting vertices and closing trials with shared stages. A fixed starting vertex uses at most 11nk transition reads before closure. | [`Polygon.quadrangle`](../AlgorithmAnalysis/Advanced/Polygon.lean#L20)<br>[`Polygon.monotone`](../AlgorithmAnalysis/Advanced/Polygon.lean#L34)<br>[`Polygon.span`](../AlgorithmAnalysis/Advanced/Polygon.lean#L55)<br>[`Polygon.step`](../AlgorithmAnalysis/Advanced/Polygon.lean#L65)<br>[`Polygon.optimal`](../AlgorithmAnalysis/Advanced/Polygon.lean#L80)<br>[`Polygon.maximum`](../AlgorithmAnalysis/Advanced/Polygon.lean#L118)<br>[`Polygon.budget`](../AlgorithmAnalysis/Advanced/Polygon.lean#L95)<br>[`Polygon.all_starts`](../AlgorithmAnalysis/Advanced/Polygon.lean#L139) |

### Packed difference tables

[Specifications and assumptions](algorithms.md#packed-difference-tables)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Four Russians for LCS](../AlgorithmAnalysis/Advanced/Strip.lean#L154)<br>[`Strip.tile`](../AlgorithmAnalysis/Advanced/Strip.lean#L51)<br>[`Strip.make`](../AlgorithmAnalysis/Advanced/Strip.lean#L231)<br>[`Strip.consult`](../AlgorithmAnalysis/Advanced/Strip.lean#L241)<br>[`Strip.pack`](../AlgorithmAnalysis/Advanced/Strip.lean#L174)<br>[`Strip.blocks`](../AlgorithmAnalysis/Advanced/Strip.lean#L122) | Upper bound | $3n^2/t$ | Table construction cell updates plus lookups. Exactly ceil(m/t) times the second length lookups for first length m. Uses indexed packed words for states and a fixed alphabet. Packing the initial strings and reading the final differences take linear work. | [`Strip.tile_spec`](../AlgorithmAnalysis/Advanced/Strip.lean#L58)<br>[`Strip.pass_spec`](../AlgorithmAnalysis/Advanced/Strip.lean#L95)<br>[`Strip.blocks_spec`](../AlgorithmAnalysis/Advanced/Strip.lean#L130)<br>[`Strip.inverse`](../AlgorithmAnalysis/Advanced/Strip.lean#L199)<br>[`Strip.bounded`](../AlgorithmAnalysis/Advanced/Strip.lean#L188)<br>[`Strip.table_ok`](../AlgorithmAnalysis/Advanced/Strip.lean#L243)<br>[`Strip.build`](../AlgorithmAnalysis/Advanced/Strip.lean#L260)<br>[`Strip.exact`](../AlgorithmAnalysis/Advanced/Strip.lean#L157)<br>[`Strip.fast`](../AlgorithmAnalysis/Advanced/Strip.lean#L282) |

### Heap maintenance

[Specifications and assumptions](algorithms.md#heap-maintenance)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Marked Fibonacci heap roots](../AlgorithmAnalysis/Advanced/FibHeap.lean#L274)<br>[`FibHeap.place`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L167)<br>[`FibHeap.consolidate`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L220)<br>[`FibHeap.rank`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L20)<br>[`FibHeap.marks`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L28)<br>[`FibHeap.bank`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L38) | Amortized bound | $10\lfloor\log_2 n\rfloor+6$ | Delete-min removal, promotions, initial root visits, links and degree slots at size n. The lists specify ranks and splices. Access by rank and known edge handle is assumed. | [`FibHeap.weight`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L43)<br>[`FibHeap.growth`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L52)<br>[`FibHeap.degree`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L60)<br>[`FibHeap.detach`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L70)<br>[`FibHeap.repair`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L86)<br>[`FibHeap.cascade`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L106)<br>[`FibHeap.stopped`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L128)<br>[`FibHeap.decrease`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L142)<br>[`FibHeap.insert`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L157)<br>[`FibHeap.carry`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L194)<br>[`FibHeap.fold`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L227)<br>[`FibHeap.promote`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L245)<br>[`FibHeap.short`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L257)<br>[`FibHeap.deletion`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L279)<br>[`FibHeap.expensive`](../AlgorithmAnalysis/Advanced/FibHeap.lean#L299) |
| [Full compression across mixed operations](../AlgorithmAnalysis/Advanced/Compression.lean#L317)<br>[`Compression.join`](../AlgorithmAnalysis/Advanced/Compression.lean#L278)<br>[`Compression.lookup`](../AlgorithmAnalysis/Advanced/Compression.lean#L274)<br>[`Compression.alpha`](../AlgorithmAnalysis/Advanced/Compression.lean#L57)<br>[`Compression.A`](../AlgorithmAnalysis/Advanced/Compression.lean#L12)<br>[`Compression.bank`](../AlgorithmAnalysis/Advanced/Compression.lean#L142) | Upper bound | $2n\alpha(n)+(6\alpha(n)+5)m$ | Parent reads and writes for m commands. A lookup alone pays 2α(n)+2 amortized. Size fields and initialization are separate. | [`Compression.grows`](../AlgorithmAnalysis/Advanced/Compression.lean#L47)<br>[`Compression.threshold`](../AlgorithmAnalysis/Advanced/Compression.lean#L59)<br>[`Compression.gain`](../AlgorithmAnalysis/Advanced/Compression.lean#L98)<br>[`Compression.walk`](../AlgorithmAnalysis/Advanced/Compression.lean#L175)<br>[`Compression.paid`](../AlgorithmAnalysis/Advanced/Compression.lean#L228)<br>[`Compression.merge`](../AlgorithmAnalysis/Advanced/Compression.lean#L234)<br>[`Compression.join_spec`](../AlgorithmAnalysis/Advanced/Compression.lean#L285)<br>[`Compression.stream`](../AlgorithmAnalysis/Advanced/Compression.lean#L327)<br>[`Compression.total`](../AlgorithmAnalysis/Advanced/Compression.lean#L352) |

### Resampling

[Specifications and assumptions](algorithms.md#resampling)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Moser–Tardos on a finite product space](../AlgorithmAnalysis/Advanced/Resample.lean#L293)<br>[`Resample.process`](../AlgorithmAnalysis/Advanced/Resample.lean#L389)<br>[`Resample.series`](../AlgorithmAnalysis/Advanced/Resample.lean#L37)<br>[`Resample.chance`](../AlgorithmAnalysis/Advanced/Resample.lean#L350)<br>[`Resample.near`](../AlgorithmAnalysis/Advanced/Resample.lean#L349) | Upper bound | $\sum_i u_i$ | Expected total resamplings as the supremum of truncated expectations. Each event has expected count at most its own witness. Excludes event detection and the internal cost of a redraw. | [`Resample.expand`](../AlgorithmAnalysis/Advanced/Resample.lean#L54)<br>[`Resample.prefix_bound`](../AlgorithmAnalysis/Advanced/Resample.lean#L149)<br>[`Resample.average`](../AlgorithmAnalysis/Advanced/Resample.lean#L231)<br>[`Resample.pay`](../AlgorithmAnalysis/Advanced/Resample.lean#L272)<br>[`Resample.expected`](../AlgorithmAnalysis/Advanced/Resample.lean#L316)<br>[`Resample.total`](../AlgorithmAnalysis/Advanced/Resample.lean#L322)<br>[`Resample.unlimited`](../AlgorithmAnalysis/Advanced/Resample.lean#L327)<br>[`Resample.independent`](../AlgorithmAnalysis/Advanced/Resample.lean#L367)<br>[`Resample.resampling`](../AlgorithmAnalysis/Advanced/Resample.lean#L414)<br>[`Resample.local_lemma`](../AlgorithmAnalysis/Advanced/Resample.lean#L442)<br>[`Resample.moser_tardos`](../AlgorithmAnalysis/Advanced/Resample.lean#L456) |
| [Floyd–Rivest sampled median](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L168)<br>[`SampleSelect.sample`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L85)<br>[`SampleSelect.finish`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L80)<br>[`SampleSelect.retain`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L331)<br>[`SampleSelect.scale`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L369) | Upper bound | $3n/2+732n/q$ | Expected key comparisons, including both sample selections and any fallback. Always at most 92n. Sampling, rank arithmetic and memory accesses are separate. | [`SampleSelect.sound`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L93)<br>[`SampleSelect.choose`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L120)<br>[`SampleSelect.fast`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L171)<br>[`SampleSelect.covariance`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L223)<br>[`SampleSelect.variance`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L242)<br>[`SampleSelect.rare`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L292)<br>[`SampleSelect.high_probability`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L302)<br>[`SampleSelect.expected`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L311)<br>[`SampleSelect.independent`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L356)<br>[`SampleSelect.diverges`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L371)<br>[`SampleSelect.finite`](../AlgorithmAnalysis/Advanced/SampleSelect.lean#L373) |

### Weighted matching

[Specifications and assumptions](algorithms.md#weighted-matching)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Dense Hungarian search](../AlgorithmAnalysis/Advanced/Assignment.lean#L313)<br>[`Hungarian.grow`](../AlgorithmAnalysis/Advanced/Assignment.lean#L281)<br>[`Hungarian.seek`](../AlgorithmAnalysis/Advanced/Assignment.lean#L227)<br>[`Hungarian.improve`](../AlgorithmAnalysis/Advanced/Assignment.lean#L108)<br>[`Hungarian.install`](../AlgorithmAnalysis/Advanced/Assignment.lean#L190) | Upper bound | $n^2(n+1)/2$ | Entries per dense scan type over all rounds. Each round uses a constant number of such scans. At most n(n+1)/2 path writes. Initial row minima and free-column initialization add quadratic work. | [`Hungarian.begin_ok`](../AlgorithmAnalysis/Advanced/Assignment.lean#L49)<br>[`Hungarian.raise`](../AlgorithmAnalysis/Advanced/Assignment.lean#L73)<br>[`Hungarian.extended`](../AlgorithmAnalysis/Advanced/Assignment.lean#L118)<br>[`Hungarian.augment`](../AlgorithmAnalysis/Advanced/Assignment.lean#L193)<br>[`Hungarian.search`](../AlgorithmAnalysis/Advanced/Assignment.lean#L239)<br>[`Hungarian.phases`](../AlgorithmAnalysis/Advanced/Assignment.lean#L291)<br>[`Hungarian.cubic`](../AlgorithmAnalysis/Advanced/Assignment.lean#L315) |

### Primal dual network design

[Specifications and assumptions](algorithms.md#primal-dual-network-design)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Simultaneous growth for Steiner forest](../AlgorithmAnalysis/Advanced/Steiner.lean#L338)<br>[`Steiner.grow`](../AlgorithmAnalysis/Advanced/Steiner.lean#L235)<br>[`Steiner.eligible`](../AlgorithmAnalysis/Advanced/Steiner.lean#L228)<br>[`Steiner.raise`](../AlgorithmAnalysis/Advanced/Steiner.lean#L232)<br>[`Steiner.merge`](../AlgorithmAnalysis/Advanced/Steiner.lean#L34) | Correctness only | n/a | Result specification | [`Steiner.contract`](../AlgorithmAnalysis/Advanced/Steiner.lean#L62) |

### Lowlinks

[Specifications and assumptions](algorithms.md#lowlinks)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [One pass strong components](../AlgorithmAnalysis/Advanced/Tarjan.lean#L338)<br>[`Tarjan.visit`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L255)<br>[`Tarjan.row`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L223)<br>[`Tarjan.push`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L83)<br>[`Tarjan.pop`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L107) | Exact | $3n+m$ | One outer test, push and pop per vertex and one examination per adjacency entry. Sets describe membership flags and popped suffixes. | [`Tarjan.start`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L86)<br>[`Tarjan.combine`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L172)<br>[`Tarjan.scanned`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L232)<br>[`Tarjan.finish`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L110)<br>[`Tarjan.returned`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L264)<br>[`Tarjan.all_roots`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L310)<br>[`Tarjan.tarjan`](../AlgorithmAnalysis/Advanced/Tarjan.lean#L340) |

### Unit networks

[Specifications and assumptions](algorithms.md#unit-networks)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Hopcroft and Karp](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L119)<br>[`UnitNetwork.pos`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L20) | Upper bound | $(4\lfloor\sqrt N\rfloor+3)(9N+5M+1)$ | Layer and search events for N network vertices and M directed support entries, with both directions stored. Building from a dense board adds a scan of the board. | [`UnitNetwork.traffic`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L36)<br>[`UnitNetwork.gap`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L72)<br>[`UnitNetwork.phase`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L121)<br>[`UnitNetwork.phases`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L146)<br>[`UnitNetwork.hk`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L163)<br>[`UnitNetwork.board`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L180)<br>[`UnitNetwork.matching`](../AlgorithmAnalysis/Advanced/UnitNetwork.lean#L198)<br>[`PathPhases.layout`](../AlgorithmAnalysis/Advanced/PathPhases.lean#L29)<br>[`PathPhases.adjacent`](../AlgorithmAnalysis/Advanced/PathPhases.lean#L45)<br>[`PathPhases.two_orders`](../AlgorithmAnalysis/Advanced/PathPhases.lean#L101) |

### Sequential splaying

[Specifications and assumptions](algorithms.md#sequential-splaying)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Ascending scans by bottom up splaying](../AlgorithmAnalysis/Advanced/Sequential.lean#L218)<br>[`Sequential.red`](../AlgorithmAnalysis/Advanced/Sequential.lean#L26)<br>[`Sequential.black`](../AlgorithmAnalysis/Advanced/Sequential.lean#L27)<br>[`Sequential.depth`](../AlgorithmAnalysis/Advanced/Sequential.lean#L21)<br>[`Sequential.chain`](../AlgorithmAnalysis/Advanced/Sequential.lean#L229) | Upper bound | $\lfloor 11n/2\rfloor-1$ | Rotations for a complete ascending scan from any nonempty n-node shape. | [`Sequential.sharp`](../AlgorithmAnalysis/Advanced/Sequential.lean#L233)<br>[`Sequential.complete`](../AlgorithmAnalysis/Advanced/Sequential.lean#L203)<br>[`Sequential.activate`](../AlgorithmAnalysis/Advanced/Sequential.lean#L63)<br>[`Sequential.pair`](../AlgorithmAnalysis/Advanced/Sequential.lean#L87)<br>[`Sequential.bottom`](../AlgorithmAnalysis/Advanced/Sequential.lean#L97)<br>[`Sequential.peel`](../AlgorithmAnalysis/Advanced/Sequential.lean#L110)<br>[`Sequential.access`](../AlgorithmAnalysis/Advanced/Sequential.lean#L152)<br>[`Sequential.work`](../AlgorithmAnalysis/Advanced/Sequential.lean#L193)<br>[`Sequential.telescoping`](../AlgorithmAnalysis/Advanced/Sequential.lean#L211)<br>[`Sequential.sequential`](../AlgorithmAnalysis/Advanced/Sequential.lean#L220) |

### Static range minima

[Specifications and assumptions](algorithms.md#static-range-minima)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Monotone masks and Euler minima](../AlgorithmAnalysis/Advanced/StaticMin.lean#L181)<br>[`StaticMin.stack`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L32)<br>[`StaticMin.mask`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L94)<br>[`StaticMin.low`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L103)<br>[`StaticMin.middle`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L166)<br>[`StaticMin.table`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L153)<br>[`StaticMin.probes`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L225)<br>[`StaticMin.budget`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L224) | Upper bound | $9n+1$ | Preprocessing budget in stack events and table entries for n positive. At most thirteen cached table and key probes per query. This counts mathematical memoization, excluding tour construction and the final vertex translation. | [`StaticMin.build`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L46)<br>[`StaticMin.suffix`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L73)<br>[`StaticMin.bit`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L98)<br>[`StaticMin.lowbit`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L107)<br>[`StaticMin.inside`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L122)<br>[`StaticMin.address`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L215)<br>[`StaticMin.sparse`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L157)<br>[`StaticMin.rmq`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L189)<br>[`StaticMin.linear`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L228)<br>[`StaticMin.constant`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L239)<br>[`StaticMin.range_lca`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L268)<br>[`StaticMin.lca`](../AlgorithmAnalysis/Advanced/StaticMin.lean#L285) |

### Integer predecessors

[Specifications and assumptions](algorithms.md#integer-predecessors)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Prefix dictionaries and sampled blocks](../AlgorithmAnalysis/Advanced/FastTrie.lean#L168)<br>[`FastTrie.xfast`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L101)<br>[`FastTrie.sample`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L136)<br>[`FastTrie.hit`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L72)<br>[`FastTrie.payload`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L98)<br>[`FastTrie.seek`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L16) | Upper bound | $\lfloor\log_2 w\rfloor+\lfloor\log_2(2w)\rfloor+3$ | Prefix probes plus sorted array key reads for a predecessor rank query. | [`FastTrie.search`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L28)<br>[`FastTrie.coarser`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L75)<br>[`FastTrie.compare`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L82)<br>[`FastTrie.longest`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L105)<br>[`FastTrie.regular`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L140)<br>[`FastTrie.small`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L146)<br>[`FastTrie.gap`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L157)<br>[`FastTrie.predecessor`](../AlgorithmAnalysis/Advanced/FastTrie.lean#L174) |
| [Wildcard fusion nodes](../AlgorithmAnalysis/Advanced/Fusion.lean#L375)<br>[`Fusion.node`](../AlgorithmAnalysis/Advanced/Fusion.lean#L145)<br>[`Fusion.descend`](../AlgorithmAnalysis/Advanced/Fusion.lean#L216)<br>[`Fusion.degree`](../AlgorithmAnalysis/Advanced/Fusion.lean#L352)<br>[`Fusion.positions`](../AlgorithmAnalysis/Advanced/Fusion.lean#L59)<br>[`Fusion.pack`](../AlgorithmAnalysis/Advanced/Fusion.lean#L304)<br>[`Fusion.field`](../AlgorithmAnalysis/Advanced/Fusion.lean#L292) | Upper bound | $8(\lfloor\log_w n\rfloor+1)+1$ | Fusion node visits including the final leaf. Construction time is outside the bound. | [`Fusion.width`](../AlgorithmAnalysis/Advanced/Fusion.lean#L62)<br>[`Fusion.leaf`](../AlgorithmAnalysis/Advanced/Fusion.lean#L73)<br>[`Fusion.closest`](../AlgorithmAnalysis/Advanced/Fusion.lean#L103)<br>[`Fusion.interval`](../AlgorithmAnalysis/Advanced/Fusion.lean#L117)<br>[`Fusion.side`](../AlgorithmAnalysis/Advanced/Fusion.lean#L126)<br>[`Fusion.route`](../AlgorithmAnalysis/Advanced/Fusion.lean#L155)<br>[`Fusion.packed`](../AlgorithmAnalysis/Advanced/Fusion.lean#L328)<br>[`Fusion.fits`](../AlgorithmAnalysis/Advanced/Fusion.lean#L341)<br>[`Fusion.fan_bound`](../AlgorithmAnalysis/Advanced/Fusion.lean#L345)<br>[`Fusion.tuning`](../AlgorithmAnalysis/Advanced/Fusion.lean#L354)<br>[`Fusion.subarray`](../AlgorithmAnalysis/Advanced/Fusion.lean#L227)<br>[`Fusion.fusion`](../AlgorithmAnalysis/Advanced/Fusion.lean#L378) |

### Succinct indexes

[Specifications and assumptions](algorithms.md#succinct-indexes)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Rank and select with two directory levels](../AlgorithmAnalysis/Advanced/Succinct.lean#L89)<br>[`Succinct.select`](../AlgorithmAnalysis/Advanced/Succinct.lean#L114)<br>[`Succinct.count`](../AlgorithmAnalysis/Advanced/Succinct.lean#L17)<br>[`Succinct.pos`](../AlgorithmAnalysis/Advanced/Succinct.lean#L34)<br>[`Succinct.slice`](../AlgorithmAnalysis/Advanced/Succinct.lean#L62)<br>[`Succinct.overhead`](../AlgorithmAnalysis/Advanced/Succinct.lean#L178) | Upper bound | $n+600n/t$ | Bits for both structures together when t is at least two and 2^(2t^4) ≤ n < 2^(32t^4). The excess is o(n). Both cached queries use a constant number of directory and table probes. | [`Succinct.threshold`](../AlgorithmAnalysis/Advanced/Succinct.lean#L38)<br>[`Succinct.found`](../AlgorithmAnalysis/Advanced/Succinct.lean#L54)<br>[`Succinct.part`](../AlgorithmAnalysis/Advanced/Succinct.lean#L64)<br>[`Succinct.narrow`](../AlgorithmAnalysis/Advanced/Succinct.lean#L71)<br>[`Succinct.ranking`](../AlgorithmAnalysis/Advanced/Succinct.lean#L100)<br>[`Succinct.selection`](../AlgorithmAnalysis/Advanced/Succinct.lean#L131)<br>[`Succinct.disjoint`](../AlgorithmAnalysis/Advanced/Succinct.lean#L158)<br>[`Succinct.fields`](../AlgorithmAnalysis/Advanced/Succinct.lean#L188)<br>[`Succinct.tune`](../AlgorithmAnalysis/Advanced/Succinct.lean#L229)<br>[`Succinct.overhead_bound`](../AlgorithmAnalysis/Advanced/Succinct.lean#L199)<br>[`Succinct.sublinear`](../AlgorithmAnalysis/Advanced/Succinct.lean#L246) |

### Difference covers

[Specifications and assumptions](algorithms.md#difference-covers)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Skew suffix arrays](../AlgorithmAnalysis/Advanced/Difference.lean#L346)<br>[`Difference.finish`](../AlgorithmAnalysis/Advanced/Difference.lean#L291)<br>[`Difference.code`](../AlgorithmAnalysis/Advanced/Difference.lean#L115)<br>[`Difference.reduce`](../AlgorithmAnalysis/Advanced/Difference.lean#L118)<br>[`Difference.raw`](../AlgorithmAnalysis/Advanced/Difference.lean#L117)<br>[`Difference.budget`](../AlgorithmAnalysis/Advanced/Difference.lean#L377) | Upper bound | $576n+6B$ | Radix scatter and bucket visits plus a budget of five linear passes per level and cubic direct work below length 25. This assumes word addressing and linear scans for inverse and triple names. | [`Difference.groups`](../AlgorithmAnalysis/Advanced/Difference.lean#L84)<br>[`Difference.triples`](../AlgorithmAnalysis/Advanced/Difference.lean#L366)<br>[`Difference.location`](../AlgorithmAnalysis/Advanced/Difference.lean#L125)<br>[`Difference.transfer`](../AlgorithmAnalysis/Advanced/Difference.lean#L130)<br>[`Difference.rank_lt`](../AlgorithmAnalysis/Advanced/Difference.lean#L161)<br>[`Difference.sampled`](../AlgorithmAnalysis/Advanced/Difference.lean#L178)<br>[`Difference.invert`](../AlgorithmAnalysis/Advanced/Difference.lean#L225)<br>[`Difference.cross`](../AlgorithmAnalysis/Advanced/Difference.lean#L268)<br>[`Difference.merge_eq`](../AlgorithmAnalysis/Advanced/Difference.lean#L277)<br>[`Difference.lists`](../AlgorithmAnalysis/Advanced/Difference.lean#L297)<br>[`Difference.shrink`](../AlgorithmAnalysis/Advanced/Difference.lean#L343)<br>[`Difference.suffixes`](../AlgorithmAnalysis/Advanced/Difference.lean#L354)<br>[`Difference.linear`](../AlgorithmAnalysis/Advanced/Difference.lean#L384)<br>[`Difference.dc3`](../AlgorithmAnalysis/Advanced/Difference.lean#L399) |

### Undirected lowlinks

[Specifications and assumptions](algorithms.md#undirected-lowlinks)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Bridges articulation points and blocks](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L41)<br>[`CutsDFS.compute`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L291)<br>[`CutsDFS.label`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L221)<br>[`CutsDFS.view`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L202)<br>[`CutsDFS.cost`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L353) | Exact | $2n+5m$ | Two vertex events, two adjacency examinations per edge, one minimum contribution and one push and pop per undirected edge when retaining an edge stack. | [`CutsDFS.crossing`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L53)<br>[`CutsDFS.escape`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L89)<br>[`CutsDFS.bridge`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L158)<br>[`CutsDFS.other`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L314)<br>[`CutsDFS.root`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L143)<br>[`CutsDFS.nonroot`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L129)<br>[`CutsDFS.connected`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L332)<br>[`CutsDFS.block_label`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L257)<br>[`CutsDFS.edge_view`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L204)<br>[`CutsDFS.postorder`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L294)<br>[`CutsDFS.scans`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L355)<br>[`CutsDFS.report`](../AlgorithmAnalysis/Advanced/CutsDFS.lean#L365) |

### Euler tour forests

[Specifications and assumptions](algorithms.md#euler-tour-forests)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Balanced dynamic Euler tours](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L75)<br>[`EulerTrees.Mark`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L32)<br>[`EulerTrees.Apart`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L76) | Upper bound | $5\lfloor\log_2 N\rfloor$ | Level charges for one split at a known handle in a sequence of N leaves. A join costs one plus the height difference. Each dynamic operation uses a constant number of these primitives. | [`EulerTrees.singleton`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L215)<br>[`EulerTrees.atHandle`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L67)<br>[`EulerTrees.reroot`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L233)<br>[`EulerTrees.linking`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L183)<br>[`EulerTrees.cut`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L102)<br>[`EulerTrees.cutAt`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L222)<br>[`EulerTrees.component`](../AlgorithmAnalysis/Advanced/EulerTrees.lean#L218)<br>[`Sequence23.height`](../AlgorithmAnalysis/Advanced/Sequence23.lean#L24)<br>[`Sequence23.joinSide`](../AlgorithmAnalysis/Advanced/Sequence23.lean#L53)<br>[`Sequence23.join`](../AlgorithmAnalysis/Advanced/Sequence23.lean#L70)<br>[`Sequence23.split`](../AlgorithmAnalysis/Advanced/Sequence23.lean#L157)<br>[`Sequence23.handle`](../AlgorithmAnalysis/Advanced/Sequence23.lean#L168) |

### Nearest pairs

[Specifications and assumptions](algorithms.md#nearest-pairs)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Closest pair by merging and grid rebuilding](../AlgorithmAnalysis/Advanced/Closest.lean#L284)<br>[`Closest.grid`](../AlgorithmAnalysis/Advanced/Closest.lean#L124)<br>[`Closest.window`](../AlgorithmAnalysis/Advanced/Closest.lean#L215)<br>[`Closest.expected`](../AlgorithmAnalysis/Advanced/Closest.lean#L185) | Upper bound | $31n(1+\lfloor\log_2 n\rfloor)$ | Strip and merge budget excluding initial sort. Random insertion uses at most 53n expected cell probes, distance tests and insertions including rebuilds, with constant expected hash work per operation. | [`Closest.nearby`](../AlgorithmAnalysis/Advanced/Closest.lean#L29)<br>[`Closest.packing`](../AlgorithmAnalysis/Advanced/Closest.lean#L58)<br>[`Closest.chosen`](../AlgorithmAnalysis/Advanced/Closest.lean#L107)<br>[`Closest.update`](../AlgorithmAnalysis/Advanced/Closest.lean#L135)<br>[`Closest.bounded`](../AlgorithmAnalysis/Advanced/Closest.lean#L128)<br>[`Closest.backwards`](../AlgorithmAnalysis/Advanced/Closest.lean#L169)<br>[`Closest.average`](../AlgorithmAnalysis/Advanced/Closest.lean#L193)<br>[`Closest.combine`](../AlgorithmAnalysis/Advanced/Closest.lean#L233)<br>[`Closest.deterministic`](../AlgorithmAnalysis/Advanced/Closest.lean#L295)<br>[`Closest.sorted_scan`](../AlgorithmAnalysis/Advanced/Closest.lean#L357)<br>[`Closest.answer`](../AlgorithmAnalysis/Advanced/Closest.lean#L351) |

### Sampled spanning forests

[Specifications and assumptions](algorithms.md#sampled-spanning-forests)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Karger Klein Tarjan](../AlgorithmAnalysis/Advanced/SampleForest.lean#L434)<br>[`SampleForest.picks`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L241)<br>[`SampleForest.keep`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L25)<br>[`SampleForest.draw`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L166)<br>[`SampleForest.work`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L397) | Upper bound | $2m+4n$ | Expected edge and forest-size units across the recursion, up to a fixed cost per unit for contraction, sampling and linear filtering. The input indexing denotes priority order and never charges a sort. | [`SampleForest.filter`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L46)<br>[`SampleForest.contract`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L70)<br>[`SampleForest.scan_order`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L96)<br>[`SampleForest.size`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L142)<br>[`SampleForest.sampling`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L315)<br>[`SampleForest.quarter`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L370)<br>[`SampleForest.recursive_step`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L384)<br>[`SampleForest.correct`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L442)<br>[`SampleForest.linear`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L404)<br>[`SampleForest.full`](../AlgorithmAnalysis/Advanced/SampleForest.lean#L459) |

### Segment events

[Specifications and assumptions](algorithms.md#segment-events)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Segment intersections by vertical sweep](../AlgorithmAnalysis/Advanced/Sweep.lean#L137)<br>[`Sweep.edges`](../AlgorithmAnalysis/Advanced/Sweep.lean#L34)<br>[`Sweep.edits`](../AlgorithmAnalysis/Advanced/Sweep.lean#L230)<br>[`Sweep.work`](../AlgorithmAnalysis/Advanced/Sweep.lean#L253) | Upper bound | $20n+9z$ | Dictionary operations for n segments and z intersecting pairs. Each takes logarithmic work with balanced trees, and detection can stop at the first crossing. | [`Sweep.capacity`](../AlgorithmAnalysis/Advanced/Sweep.lean#L57)<br>[`Sweep.bridge`](../AlgorithmAnalysis/Advanced/Sweep.lean#L70)<br>[`Sweep.changes`](../AlgorithmAnalysis/Advanced/Sweep.lean#L92)<br>[`Sweep.ordered`](../AlgorithmAnalysis/Advanced/Sweep.lean#L140)<br>[`Sweep.first`](../AlgorithmAnalysis/Advanced/Sweep.lean#L155)<br>[`Sweep.next_event`](../AlgorithmAnalysis/Advanced/Sweep.lean#L179)<br>[`Sweep.local_step`](../AlgorithmAnalysis/Advanced/Sweep.lean#L203)<br>[`Sweep.updates`](../AlgorithmAnalysis/Advanced/Sweep.lean#L239)<br>[`Sweep.budget`](../AlgorithmAnalysis/Advanced/Sweep.lean#L256) |

### Incremental triangulation

[Specifications and assumptions](algorithms.md#incremental-triangulation)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Delaunay conflict lists](../AlgorithmAnalysis/Advanced/Delaunay.lean#L23)<br>[`Delaunay.born`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L26)<br>[`Delaunay.lost`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L29)<br>[`Delaunay.average`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L163)<br>[`Delaunay.expected`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L181)<br>[`Delaunay.blend`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L204)<br>[`Delaunay.candidates`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L233) | Upper bound | $3n+96n(1+\lfloor\log_2 n\rfloor)$ | Expected incident disk conflict entries over all record creations, including initialization. At most 24 expected record creations per insertion. Reverse pointers and constant work per incident edge or conflict suffice. | [`Delaunay.defining`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L39)<br>[`Delaunay.killing`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L52)<br>[`Delaunay.creation`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L59)<br>[`Delaunay.incidence`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L76)<br>[`Delaunay.adjacent`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L95)<br>[`Delaunay.constant_changes`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L131)<br>[`Delaunay.location`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L137)<br>[`Delaunay.lists`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L155)<br>[`Delaunay.logarithmic`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L184)<br>[`Delaunay.fan`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L214)<br>[`Delaunay.redistribute`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L236)<br>[`Delaunay.boundary`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L275)<br>[`Delaunay.amortize`](../AlgorithmAnalysis/Advanced/Delaunay.lean#L254) |

### Supporting lines

[Specifications and assumptions](algorithms.md#supporting-lines)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Jarvis Graham and Chan](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L295)<br>[`PlanarHull.scan`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L160)<br>[`PlanarHull.binary`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L279)<br>[`PlanarHull.candidates`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L320)<br>[`PlanarHull.trial`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L358)<br>[`PlanarHull.attempts`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L370) | Upper bound | $36n(1+\lfloor\log_2 h\rfloor)$ | Per chain including group sorting budgets and all failed guesses for h steps. Jarvis scans n sites per step. Graham uses at most 2n turn tests beyond sorting. | [`PlanarHull.stack`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L110)<br>[`PlanarHull.popping`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L153)<br>[`PlanarHull.graham`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L168)<br>[`PlanarHull.jarvis`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L298)<br>[`PlanarHull.partition`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L198)<br>[`PlanarHull.halve`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L237)<br>[`PlanarHull.tangent`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L283)<br>[`PlanarHull.compress`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L323)<br>[`PlanarHull.trial_cost`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L361)<br>[`PlanarHull.geometric`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L374)<br>[`PlanarHull.chan`](../AlgorithmAnalysis/Advanced/PlanarHull.lean#L387) |

### Strong probable prime testing

[Specifications and assumptions](algorithms.md#strong-probable-prime-testing)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Miller Rabin](../AlgorithmAnalysis/Advanced/Primality.lean#L360)<br>[`Primality.power`](../AlgorithmAnalysis/Advanced/Primality.lean#L311)<br>[`Primality.squares`](../AlgorithmAnalysis/Advanced/Primality.lean#L337)<br>[`Primality.products`](../AlgorithmAnalysis/Advanced/Primality.lean#L377)<br>[`Primality.probability`](../AlgorithmAnalysis/Advanced/Primality.lean#L297)<br>[`Primality.bits`](../AlgorithmAnalysis/Advanced/Primality.lean#L394) | Upper bound | $2r\lfloor\log_2 n\rfloor$ | Modular products with binary powering. With b bits per residue the double-and-add model also gives at most 13r(b+1)^3 bit positions processed, charging three passes per reduced addition. | [`Primality.after`](../AlgorithmAnalysis/Advanced/Primality.lean#L29)<br>[`Primality.prime_round`](../AlgorithmAnalysis/Advanced/Primality.lean#L63)<br>[`Primality.disjoint_levels`](../AlgorithmAnalysis/Advanced/Primality.lean#L45)<br>[`Primality.half`](../AlgorithmAnalysis/Advanced/Primality.lean#L89)<br>[`Primality.crt`](../AlgorithmAnalysis/Advanced/Primality.lean#L113)<br>[`Primality.three`](../AlgorithmAnalysis/Advanced/Primality.lean#L138)<br>[`Primality.two`](../AlgorithmAnalysis/Advanced/Primality.lean#L146)<br>[`Primality.repeated`](../AlgorithmAnalysis/Advanced/Primality.lean#L196)<br>[`Primality.composite`](../AlgorithmAnalysis/Advanced/Primality.lean#L240)<br>[`Primality.quarter`](../AlgorithmAnalysis/Advanced/Primality.lean#L290)<br>[`Primality.independent`](../AlgorithmAnalysis/Advanced/Primality.lean#L300)<br>[`Primality.powering`](../AlgorithmAnalysis/Advanced/Primality.lean#L319)<br>[`Primality.sequence`](../AlgorithmAnalysis/Advanced/Primality.lean#L342)<br>[`Primality.implements`](../AlgorithmAnalysis/Advanced/Primality.lean#L364)<br>[`Primality.arithmetic`](../AlgorithmAnalysis/Advanced/Primality.lean#L379)<br>[`Primality.bit_budget`](../AlgorithmAnalysis/Advanced/Primality.lean#L396) |

### Balanced allocations

[Specifications and assumptions](algorithms.md#balanced-allocations)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Maximum load with one or two probes](../AlgorithmAnalysis/Advanced/Choices.lean#L120)<br>[`Choices.frac`](../AlgorithmAnalysis/Advanced/Choices.lean#L121)<br>[`Choices.barrier`](../AlgorithmAnalysis/Advanced/Choices.lean#L257)<br>[`Choices.ceiling`](../AlgorithmAnalysis/Advanced/Choices.lean#L338)<br>[`Choices.probes`](../AlgorithmAnalysis/Advanced/Choices.lean#L494) | Exact | $cn$ | Bin probes for c choices per placement. The maximum-load bounds concern the same n placements. | [`Choices.conserved`](../AlgorithmAnalysis/Advanced/Choices.lean#L139)<br>[`Choices.step`](../AlgorithmAnalysis/Advanced/Choices.lean#L166)<br>[`Choices.moments`](../AlgorithmAnalysis/Advanced/Choices.lean#L65)<br>[`Choices.tail`](../AlgorithmAnalysis/Advanced/Choices.lean#L105)<br>[`Choices.lower_hit`](../AlgorithmAnalysis/Advanced/Choices.lean#L211)<br>[`Choices.lower_max`](../AlgorithmAnalysis/Advanced/Choices.lean#L322)<br>[`Choices.single`](../AlgorithmAnalysis/Advanced/Choices.lean#L261)<br>[`Choices.double`](../AlgorithmAnalysis/Advanced/Choices.lean#L266)<br>[`Choices.upper`](../AlgorithmAnalysis/Advanced/Choices.lean#L350)<br>[`Choices.two_max`](../AlgorithmAnalysis/Advanced/Choices.lean#L408)<br>[`Choices.one_max`](../AlgorithmAnalysis/Advanced/Choices.lean#L466)<br>[`Choices.mean_and_cost`](../AlgorithmAnalysis/Advanced/Choices.lean#L497) |

### High load hashing

[Specifications and assumptions](algorithms.md#high-load-hashing)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Ordinary probing and graveyard hashing](../AlgorithmAnalysis/Advanced/Probing.lean#L19)<br>[`Probing.step`](../AlgorithmAnalysis/Advanced/Probing.lean#L84)<br>[`Probing.reads`](../AlgorithmAnalysis/Advanced/Probing.lean#L85)<br>[`Probing.dense`](../AlgorithmAnalysis/Advanced/Probing.lean#L175)<br>[`Probing.inspected`](../AlgorithmAnalysis/Advanced/Probing.lean#L196)<br>[`Probing.scan`](../AlgorithmAnalysis/Advanced/Probing.lean#L199)<br>[`Probing.claims`](../AlgorithmAnalysis/Advanced/Probing.lean#L266) | Upper bound | $12x-1/2$ | Expected ordered insertion scan units before rebuilding. A linear rebuild of c units per slot every n/(4x) operations costs another 4cx per operation. | [`Probing.expansion`](../AlgorithmAnalysis/Advanced/Probing.lean#L37)<br>[`Probing.backlog`](../AlgorithmAnalysis/Advanced/Probing.lean#L49)<br>[`Probing.slot`](../AlgorithmAnalysis/Advanced/Probing.lean#L62)<br>[`Probing.drift`](../AlgorithmAnalysis/Advanced/Probing.lean#L107)<br>[`Probing.energy`](../AlgorithmAnalysis/Advanced/Probing.lean#L116)<br>[`Probing.duration`](../AlgorithmAnalysis/Advanced/Probing.lean#L127)<br>[`Probing.classical_cost`](../AlgorithmAnalysis/Advanced/Probing.lean#L156)<br>[`Probing.capacity`](../AlgorithmAnalysis/Advanced/Probing.lean#L179)<br>[`Probing.block_bound`](../AlgorithmAnalysis/Advanced/Probing.lean#L214)<br>[`Probing.graveyard`](../AlgorithmAnalysis/Advanced/Probing.lean#L240)<br>[`Probing.domination`](../AlgorithmAnalysis/Advanced/Probing.lean#L272)<br>[`Probing.ordered_bound`](../AlgorithmAnalysis/Advanced/Probing.lean#L294)<br>[`Probing.rebuild`](../AlgorithmAnalysis/Advanced/Probing.lean#L256) |

### General matching

[Specifications and assumptions](algorithms.md#general-matching)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Edmonds search by shrinking even ears](../AlgorithmAnalysis/Advanced/Blossom.lean#L568)<br>[`Blossom.factor`](../AlgorithmAnalysis/Advanced/Blossom.lean#L38)<br>[`Blossom.outer`](../AlgorithmAnalysis/Advanced/Blossom.lean#L131)<br>[`Blossom.inner`](../AlgorithmAnalysis/Advanced/Blossom.lean#L333)<br>[`Blossom.closed`](../AlgorithmAnalysis/Advanced/Blossom.lean#L385)<br>[`Blossom.scans`](../AlgorithmAnalysis/Advanced/Blossom.lean#L616) | Upper bound | $(\lfloor n/2\rfloor+1)(n+1)m$ | Adjacency entries examined if the list of m entries is scanned anew at each stage, including the last unsuccessful search. At most n grows and contractions combined per phase. Representation and matching reconstruction work are separate. | [`Blossom.parity`](../AlgorithmAnalysis/Advanced/Blossom.lean#L28)<br>[`Blossom.close`](../AlgorithmAnalysis/Advanced/Blossom.lean#L69)<br>[`Blossom.extend`](../AlgorithmAnalysis/Advanced/Blossom.lean#L90)<br>[`Blossom.expose`](../AlgorithmAnalysis/Advanced/Blossom.lean#L191)<br>[`Blossom.augment`](../AlgorithmAnalysis/Advanced/Blossom.lean#L227)<br>[`Blossom.peel`](../AlgorithmAnalysis/Advanced/Blossom.lean#L252)<br>[`Blossom.shrink`](../AlgorithmAnalysis/Advanced/Blossom.lean#L277)<br>[`Blossom.balance`](../AlgorithmAnalysis/Advanced/Blossom.lean#L335)<br>[`Blossom.dual`](../AlgorithmAnalysis/Advanced/Blossom.lean#L388)<br>[`Blossom.optimal`](../AlgorithmAnalysis/Advanced/Blossom.lean#L432)<br>[`Blossom.explore`](../AlgorithmAnalysis/Advanced/Blossom.lean#L517)<br>[`Blossom.complete`](../AlgorithmAnalysis/Advanced/Blossom.lean#L571)<br>[`Blossom.solve`](../AlgorithmAnalysis/Advanced/Blossom.lean#L586)<br>[`Blossom.edmonds`](../AlgorithmAnalysis/Advanced/Blossom.lean#L618) |

### Preferred paths

[Specifications and assumptions](algorithms.md#preferred-paths)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Link cut trees by bottom up splaying](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L147)<br>[`DynamicPath.expose`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L314)<br>[`DynamicPath.splice`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L262)<br>[`DynamicPath.link`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L399)<br>[`DynamicPath.cut`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L400)<br>[`DynamicPath.aggregate`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L366)<br>[`DynamicPath.reverse`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L373) | Amortized bound | $10\lfloor\log_2 n\rfloor+5$ | Per expose, endpoint splay, lazy reversal, root join or split in rotations and constant path edits. Each link, cut or path operation uses a constant number of these primitives. Mixed traces include initial and final potentials. | [`DynamicPath.apart`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L37)<br>[`DynamicPath.pair`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L105)<br>[`DynamicPath.access`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L166)<br>[`DynamicPath.conserve`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L264)<br>[`DynamicPath.representation`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L538)<br>[`DynamicPath.route_correct`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L338)<br>[`DynamicPath.splice_step`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L288)<br>[`DynamicPath.expose_cost`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L343)<br>[`DynamicPath.query`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L369)<br>[`DynamicPath.reroot`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L377)<br>[`DynamicPath.link_path`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L402)<br>[`DynamicPath.cut_path`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L413)<br>[`DynamicPath.ready`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L461)<br>[`DynamicPath.one`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L494)<br>[`DynamicPath.amortized`](../AlgorithmAnalysis/Advanced/DynamicPath.lean#L508) |

### Negative lengths

[Specifications and assumptions](algorithms.md#negative-lengths)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Scaling shortest paths with randomized separators](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L356)<br>[`ScalePaths.finish`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L485)<br>[`ScalePaths.patch`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L274)<br>[`ScalePaths.expense`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L520)<br>[`ScalePaths.changes`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L562) | Upper bound | $r(2nH+(1+\lfloor\log_2 n\rfloor)(C+n(2K+2)H))$ | Expected work over r binary scales. With K logarithmic squared, H logarithmic, C near-linear and polynomial weights the reduction is near-linear. Phase labels are mathematical minima, with only strict improvements charged after initialization. | [`ScalePaths.simple`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L84)<br>[`ScalePaths.phase`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L130)<br>[`ScalePaths.base_phase`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L575)<br>[`ScalePaths.bellman`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L198)<br>[`ScalePaths.improvements`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L565)<br>[`ScalePaths.scale`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L177)<br>[`ScalePaths.shorter`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L256)<br>[`ScalePaths.fix`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L277)<br>[`ScalePaths.crossings`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L299)<br>[`ScalePaths.layer`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L341)<br>[`ScalePaths.repeated`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L362)<br>[`ScalePaths.smaller`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L425)<br>[`ScalePaths.reduction`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L436)<br>[`ScalePaths.all_scales`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L526)<br>[`ScalePaths.width`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L542)<br>[`ScalePaths.bit_range`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L552)<br>[`ScalePaths.prepared`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L496)<br>[`ScalePaths.shortest`](../AlgorithmAnalysis/Advanced/ScalePaths.lean#L506) |

### Geodesics in a sleeve

[Specifications and assumptions](algorithms.md#geodesics-in-a-sleeve)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Euclidean funnel through a triangle corridor](../AlgorithmAnalysis/Advanced/Funnel.lean#L299)<br>[`Funnel.answer`](../AlgorithmAnalysis/Advanced/Funnel.lean#L261)<br>[`Funnel.sleeve`](../AlgorithmAnalysis/Advanced/Funnel.lean#L307)<br>[`Funnel.budget`](../AlgorithmAnalysis/Advanced/Funnel.lean#L303)<br>[`Funnel.turnOK`](../AlgorithmAnalysis/Advanced/Funnel.lean#L45) | Upper bound | $14m+3$ | For m portals, charges for two-ended wedge scans, pushes, pops, apex advances, final fan lookup and reconstruction of turns with persistent back pointers. | [`Funnel.interpolate`](../AlgorithmAnalysis/Advanced/Funnel.lean#L50)<br>[`Funnel.aim`](../AlgorithmAnalysis/Advanced/Funnel.lean#L70)<br>[`Funnel.supported`](../AlgorithmAnalysis/Advanced/Funnel.lean#L105)<br>[`Funnel.shortest`](../AlgorithmAnalysis/Advanced/Funnel.lean#L123)<br>[`Funnel.cover`](../AlgorithmAnalysis/Advanced/Funnel.lean#L198)<br>[`Funnel.update`](../AlgorithmAnalysis/Advanced/Funnel.lean#L219)<br>[`Funnel.charge`](../AlgorithmAnalysis/Advanced/Funnel.lean#L236)<br>[`Funnel.invariant`](../AlgorithmAnalysis/Advanced/Funnel.lean#L249)<br>[`Funnel.traverse`](../AlgorithmAnalysis/Advanced/Funnel.lean#L312)<br>[`Funnel.solve`](../AlgorithmAnalysis/Advanced/Funnel.lean#L324) |

### Standard two pass pairing heaps

[Specifications and assumptions](algorithms.md#standard-two-pass-pairing-heaps)

| Algorithm and source | Result | Count | Unit and scope | Lean evidence |
| --- | --- | --- | --- | --- |
| [Deferred links in pairing heaps](../AlgorithmAnalysis/Advanced/Pairing.lean#L88)<br>[`Pairing.pairs`](../AlgorithmAnalysis/Advanced/Pairing.lean#L76)<br>[`Pairing.assemble`](../AlgorithmAnalysis/Advanced/Pairing.lean#L84)<br>[`Pairing.lower`](../AlgorithmAnalysis/Advanced/Pairing.lean#L258)<br>[`Pairing.fee`](../AlgorithmAnalysis/Advanced/Pairing.lean#L294)<br>[`Pairing.credit`](../AlgorithmAnalysis/Advanced/Pairing.lean#L296)<br>[`Pairing.accounts`](../AlgorithmAnalysis/Advanced/Pairing.lean#L427) | Amortized bound | $4\lfloor\log_2 n\rfloor$ | Delete-min links with n remaining nodes and log of zero taken as zero. A nonroot decrease on a subtree of size s costs one immediate link and has charge 1+2(floor(log n)−floor(log s)), with n the number of nonroot nodes. A meld charges two more using the smaller input size for s and the combined size minus one for n. Mixed traces retain both endpoint potentials. | [`Pairing.least`](../AlgorithmAnalysis/Advanced/Pairing.lean#L44)<br>[`Pairing.link`](../AlgorithmAnalysis/Advanced/Pairing.lean#L58)<br>[`Pairing.link_order`](../AlgorithmAnalysis/Advanced/Pairing.lean#L68)<br>[`Pairing.first`](../AlgorithmAnalysis/Advanced/Pairing.lean#L90)<br>[`Pairing.second`](../AlgorithmAnalysis/Advanced/Pairing.lean#L125)<br>[`Pairing.sorted`](../AlgorithmAnalysis/Advanced/Pairing.lean#L154)<br>[`Pairing.counted`](../AlgorithmAnalysis/Advanced/Pairing.lean#L200)<br>[`Pairing.deletion`](../AlgorithmAnalysis/Advanced/Pairing.lean#L179)<br>[`Pairing.splice`](../AlgorithmAnalysis/Advanced/Pairing.lean#L221)<br>[`Pairing.remains`](../AlgorithmAnalysis/Advanced/Pairing.lean#L242)<br>[`Pairing.decrease`](../AlgorithmAnalysis/Advanced/Pairing.lean#L260)<br>[`Pairing.meld`](../AlgorithmAnalysis/Advanced/Pairing.lean#L272)<br>[`Pairing.amortized`](../AlgorithmAnalysis/Advanced/Pairing.lean#L313)<br>[`Pairing.moves`](../AlgorithmAnalysis/Advanced/Pairing.lean#L362)<br>[`Pairing.deferred`](../AlgorithmAnalysis/Advanced/Pairing.lean#L378)<br>[`Pairing.rank_drop`](../AlgorithmAnalysis/Advanced/Pairing.lean#L396)<br>[`Pairing.threshold`](../AlgorithmAnalysis/Advanced/Pairing.lean#L409)<br>[`Pairing.transfer`](../AlgorithmAnalysis/Advanced/Pairing.lean#L435)<br>[`Pairing.insufficient`](../AlgorithmAnalysis/Advanced/Pairing.lean#L444) |
