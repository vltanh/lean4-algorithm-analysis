# Algorithm Analysis in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml?query=branch%3Amain)

Use AlgorithmAnalysis when you need to prove **what a procedure returns** and **how much work it can do**. You can reuse a verified algorithm, put a cost bound on your own Lean code, or compare execution budgets when different operations have different prices.

[Algorithms by problem](#algorithms-by-problem) · [Complexity results](#complexity-results) · [Textbooks](docs/roadmap.md#textbooks) · [Source tree](AlgorithmAnalysis/) · [Worked examples](examples/) · [Library guide](docs/analysis.md) · [AMS paper (PDF)](docs/paper/main.pdf) · [Applications (PDF)](docs/paper/supporting_results.pdf) · [LaTeX sources](docs/paper/) · [Results](docs/results.md)

Browse by the problem you want to solve. The [catalog](docs/algorithms.md) places different implementations, analyses and counterexamples together. For example, [topological ordering](docs/algorithms.md#dependencies-and-directed-cycles) compares repeated source tests, an indegree queue and DFS. The [cost table](docs/complexity.md#dependencies-and-directed-cycles) identifies which operations each proof counts.

## Try it

With [Elan](https://github.com/leanprover/elan) installed, run these commands in this checkout.

```bash
lake exe cache get
lake build AlgorithmAnalysis
lake env lean examples/Start.lean
```

**How many comparisons does insertion sort need?** The [example](examples/Start.lean) runs the algorithm and then applies a theorem to an arbitrary input.

```lean
import AlgorithmAnalysis.Sequences.Ordering

open AlgorithmAnalysis.Ordering

#eval insertion [1, 2, 3, 4]
#eval insertion [4, 3, 2, 1]

example (xs : List Nat) :
    (insertion xs).Ensures (xs.length * (xs.length - 1) / 2) (Ordered xs) :=
  insertion_spec xs
```

Both calls return `[1, 2, 3, 4]`. The first uses **3 comparisons** and the second uses **6**. The theorem guarantees a sorted permutation and at most $n(n-1)/2$ comparisons for **every** list of length $n$. The budget counts key comparisons. It omits list allocation and elapsed time.

| I want to… | Start here |
| --- | --- |
| Decide whether presorting is worth its cost | [Compare repeated scans with a sorted index](examples/Preprocessing.lean) |
| Find the implementation and proof for a familiar algorithm | [Problem hierarchy](#algorithms-by-problem) and [catalog](docs/algorithms.md) |
| Ask whether a destination is reachable or get a path | [Give an edge list and run queries](examples/Reachability.lean) |
| Find an input that attains a bound | [Count source tests for a scheduler](examples/Elimination.lean) |
| Verify my own function | [Charge one comparison at a time and prove an early-exit bound](examples/EarlyExit.lean) |
| Count instructions in a loop | [Copy an array prefix and price its reads and writes](examples/ArrayCopy.lean) |
| Change prices without rerunning a proof | [Count tests and copies separately](examples/TwoCosts.lean) |
| Sum a range before and after a correction | [Prefix tables, difference arrays and Fenwick trees](examples/RangeSums.lean) |
| Track recent highs or count days since a higher price | [Rolling windows and stock spans](examples/Windows.lean) |
| Match a key, a prefix or a pattern within text | [Tries, naive search and Boyer–Moore](examples/TextSearch.lean) |
| Compare strings with and without gaps | [Common blocks, subsequences and palindromes](examples/Strings.lean) |
| Allocate rooms or test a deadline | [Interval scheduling and critical paths](examples/Schedules.lean) |
| Update an entry and query an interval | [Maximum subarray by scan or segment tree](examples/Intervals.lean) |
| Prove a dynamic program from its recurrence | [Compare the costs of a row and a single entry](examples/Layers.lean) |
| Find an optimum and measure the cost of finding it | [Coin change, rod cutting and matrix chains](examples/Planning.lean) |
| Test whether a run fits a choice of budgets | [Compare resource vectors and analyze a retry loop](examples/Budgets.lean) |

## Complexity results

The [full tables](docs/complexity.md) give formulas, assumptions and proof links by problem. The growth column summarizes the indicated charge. Only operations in that unit count. **Exact** refers to the formula in the linked theorem. **Attainment** links to a worst case.

Here $n$ counts vertices or items, $M$ stored arcs, $m$ edges or the other input length, $s$ starts and $A$ eligible oriented pairs. The segment tree has height $h$ and the knapsack has capacity $c$.

| Algorithm | Growth | Counted work | Lean result |
| --- | --- | --- | --- |
| [DFS](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L202) | $O(s+M)$ | Stack pops, including repeated starts. | [Exact](AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L48) |
| [BFS](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L203) | $O(s+M)$ | Queue pops and level changes for $s$ starts. | [Upper bound](AlgorithmAnalysis/Graphs/Traversal/Cost.lean#L35) |
| [Kahn by rescanning](AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82) | $O(n^2)$ | Source tests in the list implementation. Each test can scan adjacency lists. | [Bound](AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L58) · [Attainment](AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L92) |
| [Kahn with a queue](AlgorithmAnalysis/Advanced/Indegree.lean#L164) | $O(n+M)$ | Counter and FIFO events on adjacency lists. | [Upper bound](AlgorithmAnalysis/Advanced/Indegree.lean#L171) |
| [DAG path counting](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L108) | $O(n+M)$ | Vertex visits and incoming entries read. | [Exact](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L111) |
| [Kosaraju SCC](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469) | $O(n+M)$ | DFS requests in both passes. Excludes transpose construction. | [Exact](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L506) |
| [Tarjan SCC](AlgorithmAnalysis/Advanced/Tarjan.lean#L338) | $O(n+M)$ | Root tests, stack events and adjacency examinations. | [Exact](AlgorithmAnalysis/Advanced/Tarjan.lean#L340) |
| [Dijkstra](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19) | $O(1+M+n\log n)$ | Real RAM instructions from flat nonnegative arcs, including loading. | [Upper bound](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L106) |
| [Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110) | $O(nM)$ | Relaxation attempts in the signed passes. Excludes propagation. | [Exact](AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L124) |
| [Floyd–Warshall](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112) | $O(n^3)$ | Matrix machine instructions on a signed input. | [Exact](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L156) |
| [Prim](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18) | $O(1+M+n\log n)$ | Real RAM instructions for a maximum forest on symmetric lists. | [Upper bound](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L215) |
| [Kruskal](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28) | $O(m(1+\log m+\log n))$ | Key comparisons and parent reads for union by size. | [Upper bound](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L84) |
| [Stoer–Wagner](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13) | $O(nM+n^2\log n)$ | Real RAM instructions on symmetric nonnegative capacities, $n\ge 2$. | [Upper bound](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L92) |
| [Edmonds–Karp](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122) | $O(An)$ | Successful augmentations. Excludes path searches. | [Upper bound](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L124) |
| [Hungarian assignment](AlgorithmAnalysis/Advanced/Assignment.lean#L313) | $O(n^3)$ | Entries per scan type for a square cost matrix. | [Upper bound](AlgorithmAnalysis/Advanced/Assignment.lean#L315) |
| [Binary search](AlgorithmAnalysis/Core/Threshold.lean#L37) | $O(\log(n+1))$ | Probes of a monotone predicate in a range of length $n$. | [Bound](AlgorithmAnalysis/Core/Threshold.lean#L77) · [Attainment](AlgorithmAnalysis/Core/Threshold.lean#L108) |
| [Insertion sort](AlgorithmAnalysis/Sequences/Ordering.lean#L27) | $O(n^2)$ | Key comparisons. Strictly decreasing input attains the bound. | [Bound](AlgorithmAnalysis/Sequences/Ordering.lean#L117) · [Attainment](AlgorithmAnalysis/Sequences/Ordering.lean#L283) |
| [Shellsort](AlgorithmAnalysis/Sequences/ShellSort.lean#L204) | $O(n^2)$ | Key comparisons for halving gaps. | [Upper bound](AlgorithmAnalysis/Sequences/ShellSort.lean#L206) |
| [Mergesort](AlgorithmAnalysis/Sequences/Ordering.lean#L43) | $O(n\log n)$ | Key comparisons across merges. | [Upper bound](AlgorithmAnalysis/Sequences/Ordering.lean#L378) |
| [First-pivot quicksort](AlgorithmAnalysis/Sequences/Ordering.lean#L78) | $O(n^2)$ | Key comparisons with the first pivot. Nondecreasing input attains the bound. | [Bound](AlgorithmAnalysis/Sequences/Ordering.lean#L201) · [Attainment](AlgorithmAnalysis/Sequences/Ordering.lean#L305) |
| [Array heapsort](AlgorithmAnalysis/Sequences/ArrayHeapSort.lean#L25) | $O(n\log(n+1))$ | Array exchanges with separate output storage. | [Upper bound](AlgorithmAnalysis/Sequences/ArrayHeapSort.lean#L48) |
| [Counting sort](AlgorithmAnalysis/Sequences/Distribution.lean#L56) | $O(n+r)$ | Counter operations and output keys over $r$ possible keys. | [Exact](AlgorithmAnalysis/Sequences/Distribution.lean#L59) |
| [Median of medians](AlgorithmAnalysis/Advanced/Five.lean#L112) | $O(n)$ | Comparisons on distinct keys with groups of five. | [Upper bound](AlgorithmAnalysis/Advanced/Five.lean#L154) |
| [Two-pointer pair sum](AlgorithmAnalysis/Sequences/TwoPointers.lean#L137) | $O(n)$ | Endpoint sums on sorted input. | [Bound](AlgorithmAnalysis/Sequences/TwoPointers.lean#L145) · [Attainment](AlgorithmAnalysis/Sequences/TwoPointers.lean#L206) |
| [Sliding window minimum](AlgorithmAnalysis/Sequences/Windows.lean#L172) | $O(n)$ | Lifted minimum operations. | [Upper bound](AlgorithmAnalysis/Sequences/Windows.lean#L175) |
| [Kadane](AlgorithmAnalysis/Sequences/MaxSegment.lean#L66) | $O(n)$ | Comparisons allowing the empty segment. | [Exact](AlgorithmAnalysis/Sequences/MaxSegment.lean#L81) |
| [LCS](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L103) | $O(mn)$ | Interior cells for sequences of lengths $m,n$. | [Exact](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L117) |
| [Hirschberg](AlgorithmAnalysis/Advanced/Hirschberg.lean#L165) | $O(mn)$ | LCS reconstruction cells and split comparisons. | [Upper bound](AlgorithmAnalysis/Advanced/Hirschberg.lean#L244) |
| [KMP](AlgorithmAnalysis/Sequences/Pattern.lean#L59) | $O(m+n)$ | Symbol comparisons including preprocessing. | [Bound](AlgorithmAnalysis/Sequences/Pattern.lean#L566) · [Attainment](AlgorithmAnalysis/Sequences/Pattern.lean#L574) |
| [Z-algorithm](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L204) | $O(n)$ | Symbol comparisons for all prefix matches. | [Bound](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L211) · [Attainment](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L383) |
| [Kasai](AlgorithmAnalysis/Advanced/Kasai.lean#L87) | $O(n)$ | Character comparisons with an indexed suffix ordering. | [Upper bound](AlgorithmAnalysis/Advanced/Kasai.lean#L107) |
| [Static range sum](AlgorithmAnalysis/DataStructures/RangeSums.lean#L52) | $O(1)$ | Table reads after construction. | [Exact](AlgorithmAnalysis/DataStructures/RangeSums.lean#L55) |
| [Fenwick range sum](AlgorithmAnalysis/DataStructures/Fenwick.lean#L117) | $O(\log(n+1))$ | Stored sums read for a half-open interval. | [Exact](AlgorithmAnalysis/DataStructures/Fenwick.lean#L152) |
| [Segment tree query](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | $O(h)$ | Joins for a half-open interval on $2^h$ leaves. | [Sharp maximum](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L272) |
| [Sparse table construction](AlgorithmAnalysis/DataStructures/SparseTable.lean#L126) | $O(n\log(n+1))$ | Combinations on a static sequence. | [Exact](AlgorithmAnalysis/DataStructures/SparseTable.lean#L132) |
| [Matrix chain](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219) | $O(n^3)$ | Split trials to plan a product of $n$ matrices. Excludes matrix arithmetic. | [Exact](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L223) |
| [0/1 knapsack](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43) | $O(n(c+1))$ | Table cells for $n$ items at capacity $c$. | [Exact](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L111) |
| [Euclidean algorithm](AlgorithmAnalysis/Arithmetic/Euclid.lean#L20) | $O(1+\log(b+1))$ | Remainders on inputs $a,b$. | [Upper bound](AlgorithmAnalysis/Arithmetic/Euclid.lean#L78) |
| [Repeated squaring](AlgorithmAnalysis/Arithmetic/Power.lean#L37) | $O(\log(n+1))$ | Monoid multiplications for exponent $n$. | [Exact](AlgorithmAnalysis/Arithmetic/Power.lean#L61) |

## Algorithms by problem

Follow **area → problem → algorithm**. Each algorithm links to its Lean definition. The [catalog](docs/algorithms.md) pairs the code with proofs and assumptions. A † marks a checked candidate and a ‡ marks a program whose graph proof is upstream. The [textbook guide](docs/roadmap.md#textbooks) starts from a chapter.

[Graph algorithms](docs/algorithms.md#graph-algorithms) · [Search and ordering](docs/algorithms.md#search-and-ordering) · [Sequences and strings](docs/algorithms.md#sequences-and-strings) · [Data structures](docs/algorithms.md#data-structures) · [Optimization and constraint solving](docs/algorithms.md#optimization-and-constraint-solving) · [Arithmetic and transforms](docs/algorithms.md#arithmetic-and-transforms) · [Geometry and spatial search](docs/algorithms.md#geometry-and-spatial-search) · [Streaming and online algorithms](docs/algorithms.md#streaming-and-online-algorithms) · [Reusable analysis](docs/algorithms.md#reusable-analysis)

* **[Graph algorithms](docs/algorithms.md#graph-algorithms)**
  * **[Traversal and reachability](docs/algorithms.md#traversal-and-reachability)** · [Depth-first search (DFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L202), [Breadth-first search (BFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L203), [0–1 BFS](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L37), [Indexed reachability](AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L47), [Reachability from an edge list](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L86), [Batch reachability](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L96), [Transitive closure](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22), [Regular language constrained BFS](AlgorithmAnalysis/Advanced/Product.lean#L24)
  * **[Unweighted routes and metrics](docs/algorithms.md#unweighted-routes-and-metrics)** · [Shortest path by reverse BFS](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L42), [Shortest path membership](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L346), [Eccentricity](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L113), [Radius](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L117), [Diameter](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L116), [Center](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L121)
  * **[Dependencies and directed cycles](docs/algorithms.md#dependencies-and-directed-cycles)** · [Cycle detection by reachability](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L18), [Kahn by repeated source tests](AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82), [Kahn with an indegree queue](AlgorithmAnalysis/Advanced/Indegree.lean#L164), [DFS topological sort](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L37), [Transitive reduction](AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L20)
  * **[Path counts and project schedules](docs/algorithms.md#path-counts-and-project-schedules)** · [Path counting in a DAG](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L108), [Critical path method](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L156), [Project makespan](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L188)
  * **[Components and separators](docs/algorithms.md#components-and-separators)** · [Connected components](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L34), [Kosaraju SCC](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469), [Tarjan SCC in one pass](AlgorithmAnalysis/Advanced/Tarjan.lean#L338), [Tarjan SCC candidate](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L79)†, [Component ranks](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L19), [Predecessor set ranks](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L64), [Bridges and articulation points by deletion](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L32), [Lowlink bridges, cut vertices and blocks by DFS](AlgorithmAnalysis/Advanced/CutsDFS.lean#L41), [Lowlink candidate](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L77)†
  * **[Vertex peeling](docs/algorithms.md#vertex-peeling)** · [k-core](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L64), [Core numbers](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L79), [Degeneracy](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L103)
  * **[Functional graphs and rooted trees](docs/algorithms.md#functional-graphs-and-rooted-trees)** · [Floyd cycle finding](AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L232), [Binary lifting](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L22), [Ancestor queries](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L27), [Lowest common ancestor (LCA)](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L48)
  * **[Single source and multisource paths](docs/algorithms.md#single-source-and-multisource-paths)** · [Dijkstra with a hollow heap](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19), [Dijkstra with seed costs](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Dual.lean#L11), [Dijkstra with a target](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [A* with a consistent heuristic](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [A* with reopening](AlgorithmAnalysis/Advanced/Reopening.lean#L27), [Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110), [Priced Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L81), [Hop-limited shortest walks](AlgorithmAnalysis/Advanced/Layered.lean#L44), [FIFO relaxation on a positive DAG](AlgorithmAnalysis/Advanced/QueuePaths.lean#L79), [Integer shortest paths by scaling](AlgorithmAnalysis/Advanced/ScalePaths.lean#L356), [DAG shortest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L73), [DAG longest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L118), [Checking a shortest-path row](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L25)
  * **[All pairs and reweighting](docs/algorithms.md#all-pairs-and-reweighting)** · [Floyd–Warshall closure](AlgorithmAnalysis/Graphs/Paths/Closure.lean#L83), [Floyd matrix machine](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112), [Floyd–Warshall loop orders](AlgorithmAnalysis/Advanced/LoopOrder.lean#L82), [Johnson potentials](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L118), [Johnson all-pairs paths](AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L41), [Johnson with a tournament priority queue](AlgorithmAnalysis/Advanced/Ordered.lean#L238), [Johnson with ordered sets](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L150)†
  * **[Bottlenecks and propagation](docs/algorithms.md#bottlenecks-and-propagation)** · [Widest paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L41), [Minimax paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L46), [Minimax label setting](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L127), [Maximum seed propagation](AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18)
  * **[Spanning trees and forests](docs/algorithms.md#spanning-trees-and-forests)** · [Prim](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18), [Kruskal](AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L130), [Kruskal with union by size](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28), [Borůvka edge scans](AlgorithmAnalysis/Advanced/Boruvka.lean#L62), [Borůvka candidate](AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L71)†, [Karger–Klein–Tarjan sampling](AlgorithmAnalysis/Advanced/SampleForest.lean#L434), [Simultaneous growth for Steiner forest](AlgorithmAnalysis/Advanced/Steiner.lean#L338)
  * **[Global cuts and connectivity](docs/algorithms.md#global-cuts-and-connectivity)** · [Stoer–Wagner](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13), [CAPFOREST](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L365)‡, [Nagamochi–Ibaraki min cut](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L369)‡, [Edge connectivity by contraction](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L334)‡, [Edge connectivity by doubling](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L354)‡, [Hybrid edge connectivity](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L382)‡, [Threshold connectivity](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L347)‡, [Karger random contraction](AlgorithmAnalysis/Advanced/Contraction.lean#L93), [Minimum isolating cuts](AlgorithmAnalysis/Advanced/Isolation.lean#L157), [Multiway cut partition](AlgorithmAnalysis/Advanced/Multiway.lean#L44)
  * **[Sparse cut certificates](docs/algorithms.md#sparse-cut-certificates)** · [Sparse subgraph construction](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L338)‡, [Simple graph prefix repair](AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L22), [Multigraph prefix repair](AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L21)
  * **[Maximum flow and terminal cuts](docs/algorithms.md#maximum-flow-and-terminal-cuts)** · [Ford–Fulkerson path choice](AlgorithmAnalysis/Advanced/FlowChoice.lean#L27), [Ford–Fulkerson on irrational capacities](AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L139), [Edmonds–Karp](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122), [Edmonds–Karp on indexed arcs](AlgorithmAnalysis/Advanced/SparseFlow.lean#L128), [Shortest residual augmentation](AlgorithmAnalysis/Advanced/Augment.lean#L79), [Layered shortest augmentation](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L129)†, [Dinic with current arcs](AlgorithmAnalysis/Advanced/Blocking.lean#L291), [Dinic candidate](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L130)†, [Generic push–relabel](AlgorithmAnalysis/Advanced/Discharge.lean#L34), [Push–relabel candidate](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L133)†, [Path and cycle decomposition](AlgorithmAnalysis/Advanced/FlowPieces.lean#L204), [All-pairs cut values](AlgorithmAnalysis/Advanced/CutValues.lean#L253), [Gomory–Hu pair queries](AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L21)†
  * **[Matching and assignment](docs/algorithms.md#matching-and-assignment)** · [Greedy maximal matching](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L29), [Endpoint vertex cover](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L33), [Weighted vertex cover rounding](AlgorithmAnalysis/Advanced/Duality.lean#L65), [Bipartite matching and minimum cover](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L59), [Hall assignment](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L459), [Hopcroft–Karp phases](AlgorithmAnalysis/Advanced/UnitNetwork.lean#L119), [Hopcroft–Karp candidate](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L110)†, [Edmonds blossom search](AlgorithmAnalysis/Advanced/Blossom.lean#L568), [Edmonds blossom candidate](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L82)†, [Hungarian algorithm on dense costs](AlgorithmAnalysis/Advanced/Assignment.lean#L313), [Hungarian candidate](AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L44)†, [Gale–Shapley stable matching](AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L20)
  * **[Trails and tours](docs/algorithms.md#trails-and-tours)** · [Hierholzer Euler trail](AlgorithmAnalysis/Graphs/Tours/Euler.lean#L32), [Hamiltonian path](AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22), [Hamiltonian cycle](AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22), [Held–Karp traveling salesman](AlgorithmAnalysis/Advanced/HeldKarp.lean#L121), [Double-tree tour](AlgorithmAnalysis/Advanced/MetricTours.lean#L190), [Christofides tour](AlgorithmAnalysis/Advanced/MetricTours.lean#L119)
  * **[Coloring and independent sets](docs/algorithms.md#coloring-and-independent-sets)** · [Bipartite coloring](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L157), [First-fit coloring](AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L49), [Exact k-coloring](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L32), [Chromatic number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L52), [Maximal independent set](AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L51), [Independence number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L141), [Minimum vertex cover size](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L142), [Maximum independent set on a tree](AlgorithmAnalysis/Advanced/Tables.lean#L80)
  * **[Cliques and embeddings](docs/algorithms.md#cliques-and-embeddings)** · [Clique search](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L78), [Clique number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L117), [Subgraph embedding](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205), [Graph isomorphism](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205)
  * **[Implications and satisfiability](docs/algorithms.md#implications-and-satisfiability)** · [2-SAT](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L105), [Checking an implication model](AlgorithmAnalysis/Graphs/Constraints/Models.lean#L32)†, [Implication closure](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L197), [Nearest satisfying model](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L275), [Indexed 2-SAT](AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L130), [Randomized MAX SAT rounding](AlgorithmAnalysis/Advanced/Rounding.lean#L132), [Moser–Tardos resampling](AlgorithmAnalysis/Advanced/Resample.lean#L293)
  * **[Cut maximization](docs/algorithms.md#cut-maximization)** · [Weighted Max Cut](AlgorithmAnalysis/Advanced/MaxCut.lean#L67), [Goemans–Williamson hyperplane rounding](AlgorithmAnalysis/Advanced/Hyperplane.lean#L173)
  * **[Graph and formula reductions](docs/algorithms.md#graph-and-formula-reductions)** · [3-SAT to independent set](AlgorithmAnalysis/Advanced/Clauses.lean#L19), [Vertex cover to subset sum](AlgorithmAnalysis/Advanced/CoverSum.lean#L14), [3-SAT to graph coloring](AlgorithmAnalysis/Advanced/Coloring.lean#L27)

* **[Search and ordering](docs/algorithms.md#search-and-ordering)**
  * **[Finding a boundary](docs/algorithms.md#finding-a-boundary)** · [Linear search](AlgorithmAnalysis/Core/Threshold.lean#L23), [Binary search](AlgorithmAnalysis/Core/Threshold.lean#L37), [Exponential search](AlgorithmAnalysis/Sequences/Boundary.lean#L21), [Lower bound](AlgorithmAnalysis/Sequences/Boundary.lean#L83), [Upper bound](AlgorithmAnalysis/Sequences/Boundary.lean#L86), [Equal range](AlgorithmAnalysis/Sequences/Boundary.lean#L128), [Fractional cascading](AlgorithmAnalysis/Advanced/Cascade.lean#L252)
  * **[Batch frequencies](docs/algorithms.md#batch-frequencies)** · [Repeated scans](AlgorithmAnalysis/Sequences/Frequency.lean#L38), [Sort and search](AlgorithmAnalysis/Sequences/Frequency.lean#L90), [Choosing a frequency strategy](AlgorithmAnalysis/Sequences/Frequency.lean#L115)
  * **[Sorting by comparison](docs/algorithms.md#sorting-by-comparison)** · [Insertion sort](AlgorithmAnalysis/Sequences/Ordering.lean#L27), [Shellsort](AlgorithmAnalysis/Sequences/ShellSort.lean#L204), [Selection sort](AlgorithmAnalysis/Sequences/Ordering.lean#L502), [Bubble sort](AlgorithmAnalysis/Sequences/Ordering.lean#L503), [Mergesort](AlgorithmAnalysis/Sequences/Ordering.lean#L43), [First-pivot quicksort](AlgorithmAnalysis/Sequences/Ordering.lean#L78), [Dutch national flag partition](AlgorithmAnalysis/Sequences/Flag.lean#L41), [Three-way quicksort](AlgorithmAnalysis/Sequences/Flag.lean#L180), [Randomized quicksort](AlgorithmAnalysis/Advanced/QuickMean.lean#L17), [Array heapsort](AlgorithmAnalysis/Sequences/ArrayHeapSort.lean#L25), [Leftist heapsort](AlgorithmAnalysis/Sequences/HeapSort.lean#L13), [Inversion counting by merge](AlgorithmAnalysis/Advanced/Inversions.lean#L97), [Nuts and bolts](AlgorithmAnalysis/Advanced/NutsBolts.lean#L144)
  * **[Sorting by distribution and digits](docs/algorithms.md#sorting-by-distribution-and-digits)** · [Stable bucket distribution](AlgorithmAnalysis/Sequences/Radix.lean#L28), [Counting sort](AlgorithmAnalysis/Sequences/Distribution.lean#L56), [Bucket sort](AlgorithmAnalysis/Sequences/Distribution.lean#L113), [LSD radix sort](AlgorithmAnalysis/Sequences/Radix.lean#L244)
  * **[Selection and extrema](docs/algorithms.md#selection-and-extrema)** · [First-pivot Quickselect](AlgorithmAnalysis/Sequences/Selection.lean#L29), [Median](AlgorithmAnalysis/Sequences/Selection.lean#L31), [Pairwise minimum and maximum](AlgorithmAnalysis/Sequences/Selection.lean#L158), [Median of medians](AlgorithmAnalysis/Advanced/Five.lean#L112), [Floyd–Rivest sampled median](AlgorithmAnalysis/Advanced/SampleSelect.lean#L168), [Randomized Quickselect](AlgorithmAnalysis/Advanced/QuickTail.lean#L19)

* **[Sequences and strings](docs/algorithms.md#sequences-and-strings)**
  * **[Sums in sorted sequences](docs/algorithms.md#sums-in-sorted-sequences)** · [Two-pointer pair sum](AlgorithmAnalysis/Sequences/TwoPointers.lean#L137), [3SUM by fixing the first key](AlgorithmAnalysis/Sequences/TwoPointers.lean#L153)
  * **[Nearest neighbors in a sequence](docs/algorithms.md#nearest-neighbors-in-a-sequence)** · [Nearest smaller on the left](AlgorithmAnalysis/Sequences/Neighbors.lean#L119), [Stock spans](AlgorithmAnalysis/Sequences/Neighbors.lean#L125)
  * **[Sliding windows](docs/algorithms.md#sliding-windows)** · [Sliding window aggregation](AlgorithmAnalysis/Sequences/Windows.lean#L148), [Sliding window minimum](AlgorithmAnalysis/Sequences/Windows.lean#L172), [Sliding window maximum](AlgorithmAnalysis/Sequences/Windows.lean#L173)
  * **[Maximum subarray](docs/algorithms.md#maximum-subarray)** · [Kadane with an empty segment](AlgorithmAnalysis/Sequences/MaxSegment.lean#L66), [Kadane with a required entry](AlgorithmAnalysis/Sequences/MaxSegment.lean#L139), [Dynamic maximum subarray](AlgorithmAnalysis/Sequences/MaxSegment.lean#L252)
  * **[Subsequences and alignments](docs/algorithms.md#subsequences-and-alignments)** · [Longest increasing subsequence length](AlgorithmAnalysis/Sequences/Subsequence.lean#L33), [Longest increasing subsequence reconstruction](AlgorithmAnalysis/Sequences/Increasing.lean#L121), [Longest common subsequence (LCS)](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L103), [Longest common substring](AlgorithmAnalysis/DynamicProgramming/CommonSubstring.lean#L94), [Shortest common supersequence (SCS)](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L309), [Levenshtein edit distance](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L161), [Hirschberg LCS reconstruction](AlgorithmAnalysis/Advanced/Hirschberg.lean#L165), [Four Russians for LCS](AlgorithmAnalysis/Advanced/Strip.lean#L154)
  * **[Palindromes](docs/algorithms.md#palindromes)** · [Longest palindromic subsequence](AlgorithmAnalysis/DynamicProgramming/Palindrome.lean#L226), [Shortest palindromic supersequence](AlgorithmAnalysis/DynamicProgramming/Palindrome.lean#L227)
  * **[Pattern matching](docs/algorithms.md#pattern-matching)** · [Naive substring search](AlgorithmAnalysis/Sequences/Substring.lean#L157), [Bad-character table](AlgorithmAnalysis/Sequences/Substring.lean#L219), [Boyer–Moore with bad-character shifts](AlgorithmAnalysis/Sequences/Substring.lean#L246), [Failure table construction](AlgorithmAnalysis/Sequences/Pattern.lean#L50), [Knuth–Morris–Pratt (KMP)](AlgorithmAnalysis/Sequences/Pattern.lean#L59), [Z-algorithm](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L204), [Z pattern search](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L228), [String periods](AlgorithmAnalysis/Sequences/ZAlgorithm.lean#L291), [Rabin–Karp with verification](AlgorithmAnalysis/Advanced/Convolution.lean#L82), [Aho–Corasick multiple pattern search](AlgorithmAnalysis/Advanced/Aho.lean#L227), [Wildcard correlations](AlgorithmAnalysis/Advanced/Convolution.lean#L52), [Batched wildcard FFT](AlgorithmAnalysis/Advanced/FastWildcard.lean#L159)
  * **[Suffix indexes](docs/algorithms.md#suffix-indexes)** · [Compact suffix tree](AlgorithmAnalysis/Advanced/SuffixIndex.lean#L20), [DC3 suffix array](AlgorithmAnalysis/Advanced/Difference.lean#L346), [Kasai longest common prefixes](AlgorithmAnalysis/Advanced/Kasai.lean#L87)
  * **[Run length coding](docs/algorithms.md#run-length-coding)** · [Run-length encoding](AlgorithmAnalysis/Sequences/Coding/RunLength.lean#L51), [Run-length decoding](AlgorithmAnalysis/Sequences/Coding/RunLength.lean#L31)
  * **[Prefix coding](docs/algorithms.md#prefix-coding)** · [Huffman by linear selection](AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L98), [Huffman with two queues](AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L41), [Huffman with presorting](AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L378), [Prefix code decoding](AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L42)
  * **[Segmentation and line breaks](docs/algorithms.md#segmentation-and-line-breaks)** · [Word segmentation](AlgorithmAnalysis/Advanced/Breaks.lean#L73), [Line breaking](AlgorithmAnalysis/Advanced/Breaks.lean#L56)
  * **[Parsing with stacks](docs/algorithms.md#parsing-with-stacks)** · [Balanced delimiters](AlgorithmAnalysis/Sequences/Delimiters.lean#L55), [Postfix evaluation](AlgorithmAnalysis/Sequences/Postfix.lean#L48)
  * **[Automata and formal languages](docs/algorithms.md#automata-and-formal-languages)** · [NFA determinization for a suffix language](AlgorithmAnalysis/Advanced/Determinization.lean#L14), [DFA equivalence](AlgorithmAnalysis/Advanced/Product.lean#L116), [Regular expression simulation](AlgorithmAnalysis/Advanced/Regex.lean#L283), [CYK parsing](AlgorithmAnalysis/Advanced/CYK.lean#L86), [Single-tape simulation](AlgorithmAnalysis/Advanced/Tape.lean#L29)

* **[Data structures](docs/algorithms.md#data-structures)**
  * **[Singly linked lists](docs/algorithms.md#singly-linked-lists)** · [List concatenation](AlgorithmAnalysis/DataStructures/LinkedList.lean#L21), [Reversal by appending](AlgorithmAnalysis/DataStructures/LinkedList.lean#L31), [Accumulator reversal](AlgorithmAnalysis/DataStructures/LinkedList.lean#L59), [Middle of a linked list](AlgorithmAnalysis/DataStructures/LinkedList.lean#L95), [Selection from the end](AlgorithmAnalysis/DataStructures/LinkedList.lean#L143)
  * **[Queues and counters](docs/algorithms.md#queues-and-counters)** · [FIFO queue from two stacks](AlgorithmAnalysis/DataStructures/Queue.lean#L45), [Binary counter](AlgorithmAnalysis/DataStructures/Queue.lean#L186), [Dynamic array doubling](AlgorithmAnalysis/Advanced/Amortized.lean#L15)
  * **[String dictionaries](docs/algorithms.md#string-dictionaries)** · [Trie lookup](AlgorithmAnalysis/DataStructures/Trie.lean#L52), [Trie insertion](AlgorithmAnalysis/DataStructures/Trie.lean#L79), [Trie erasure](AlgorithmAnalysis/DataStructures/Trie.lean#L80), [Longest stored prefix](AlgorithmAnalysis/DataStructures/Trie.lean#L119)
  * **[Binary tree traversal](docs/algorithms.md#binary-tree-traversal)** · [Preorder traversal](AlgorithmAnalysis/DataStructures/Traversal.lean#L60), [Inorder traversal](AlgorithmAnalysis/DataStructures/Traversal.lean#L61), [Postorder traversal](AlgorithmAnalysis/DataStructures/Traversal.lean#L62), [Level-order traversal](AlgorithmAnalysis/DataStructures/Traversal.lean#L160)
  * **[Binary search trees](docs/algorithms.md#binary-search-trees)** · [Lookup](AlgorithmAnalysis/DataStructures/SearchTree.lean#L102), [Insertion](AlgorithmAnalysis/DataStructures/SearchTree.lean#L108), [Deletion](AlgorithmAnalysis/DataStructures/SearchTree.lean#L116), [Median rebuilding](AlgorithmAnalysis/DataStructures/SearchTree.lean#L42), [Optimal binary search tree](AlgorithmAnalysis/Advanced/Knuth.lean#L160)
  * **[Balanced search trees](docs/algorithms.md#balanced-search-trees)** · [AVL rotations under mixed edits](AlgorithmAnalysis/Advanced/AVL.lean#L96), [Red–black tree updates](AlgorithmAnalysis/Advanced/RedBlack.lean#L206), [B-tree lookup](AlgorithmAnalysis/Advanced/Blocks.lean#L37), [Treap insertion](AlgorithmAnalysis/Advanced/Treap.lean#L46), [Sequential access in a splay tree](AlgorithmAnalysis/Advanced/Sequential.lean#L218), [Eager scapegoat rebuilding](AlgorithmAnalysis/Advanced/Rebuild.lean#L195), [Capped skip lists](AlgorithmAnalysis/Advanced/Skip.lean#L50)
  * **[Range sums and additions](docs/algorithms.md#range-sums-and-additions)** · [Prefix sums](AlgorithmAnalysis/DataStructures/RangeSums.lean#L28), [Static range sum](AlgorithmAnalysis/DataStructures/RangeSums.lean#L52), [Difference array range addition](AlgorithmAnalysis/DataStructures/RangeSums.lean#L105), [Difference array recovery](AlgorithmAnalysis/DataStructures/RangeSums.lean#L122), [Fenwick tree construction](AlgorithmAnalysis/DataStructures/Fenwick.lean#L62), [Fenwick range sum](AlgorithmAnalysis/DataStructures/Fenwick.lean#L117), [Fenwick point addition](AlgorithmAnalysis/DataStructures/Fenwick.lean#L167), [Fenwick range addition](AlgorithmAnalysis/DataStructures/Fenwick.lean#L213), [Fenwick point query](AlgorithmAnalysis/DataStructures/Fenwick.lean#L224)
  * **[Segment trees](docs/algorithms.md#segment-trees)** · [Range products on a list](AlgorithmAnalysis/DataStructures/RangeIndex.lean#L30), [Segment tree construction](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L41), [Point update](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47), [Range query](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55), [Persistent range products](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47)
  * **[Static range queries](docs/algorithms.md#static-range-queries)** · [Sparse table construction](AlgorithmAnalysis/DataStructures/SparseTable.lean#L126), [Sparse table range minimum and maximum](AlgorithmAnalysis/DataStructures/SparseTable.lean#L146), [Static range minima and Euler tour LCA](AlgorithmAnalysis/Advanced/StaticMin.lean#L181)
  * **[Priority queues](docs/algorithms.md#priority-queues)** · [Floyd heap construction in an array](AlgorithmAnalysis/DataStructures/BinaryHeap.lean#L180), [Binary heap insertion](AlgorithmAnalysis/DataStructures/BinaryHeap.lean#L381), [Binary heap extract-min](AlgorithmAnalysis/DataStructures/BinaryHeap.lean#L284), [Bottom-up heap construction](AlgorithmAnalysis/Advanced/HeapBuild.lean#L40), [Binomial heap insertion](AlgorithmAnalysis/Advanced/Amortized.lean#L104), [Fibonacci heap delete-min](AlgorithmAnalysis/Advanced/FibHeap.lean#L274), [Two-pass pairing heap](AlgorithmAnalysis/Advanced/Pairing.lean#L88), [Leftist heap meld](AlgorithmAnalysis/DataStructures/Leftist.lean#L46), [Leftist heap insertion](AlgorithmAnalysis/DataStructures/Leftist.lean#L55), [Leftist heap extract-min](AlgorithmAnalysis/DataStructures/Leftist.lean#L215), [Hollow heap insertion](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L38), [Hollow heap increase-key](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L43), [Hollow heap delete-max](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L90)
  * **[Disjoint sets](docs/algorithms.md#disjoint-sets)** · [Quick-find connectivity](AlgorithmAnalysis/Graphs/Forests/QuickFind.lean#L26), [Quick-find unions](AlgorithmAnalysis/Graphs/Forests/QuickFind.lean#L92), [Find](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L33), [Union by size](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L38), [Path compression](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L450), [Incremental connectivity](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L44), [Union by size with full path compression](AlgorithmAnalysis/Advanced/Compression.lean#L317)
  * **[Tree paths and dynamic forests](docs/algorithms.md#tree-paths-and-dynamic-forests)** · [Heavy-light decomposition](AlgorithmAnalysis/Advanced/ChainQueries.lean#L133), [Link–cut trees](AlgorithmAnalysis/Advanced/DynamicPath.lean#L147), [Dynamic Euler tour trees](AlgorithmAnalysis/Advanced/EulerTrees.lean#L75)
  * **[Integer keys and succinct indexes](docs/algorithms.md#integer-keys-and-succinct-indexes)** · [van Emde Boas predecessor](AlgorithmAnalysis/Advanced/Universe.lean#L39), [X-fast and sampled Y-fast tries](AlgorithmAnalysis/Advanced/FastTrie.lean#L168), [Fusion nodes](AlgorithmAnalysis/Advanced/Fusion.lean#L375), [Succinct rank and select](AlgorithmAnalysis/Advanced/Succinct.lean#L89)
  * **[Hash tables and allocation](docs/algorithms.md#hash-tables-and-allocation)** · [Bloom filter lookup](AlgorithmAnalysis/Advanced/Bloom.lean#L17), [Separate chaining](AlgorithmAnalysis/Advanced/Hashing.lean#L33), [Two-level perfect hashing](AlgorithmAnalysis/Advanced/PerfectHash.lean#L229), [Cuckoo lookup](AlgorithmAnalysis/Advanced/TwoTables.lean#L19), [Linear probing and graveyard hashing](AlgorithmAnalysis/Advanced/Probing.lean#L19), [One choice versus two choices](AlgorithmAnalysis/Advanced/Choices.lean#L120)

* **[Optimization and constraint solving](docs/algorithms.md#optimization-and-constraint-solving)**
  * **[Grid paths](docs/algorithms.md#grid-paths)** · [Counting paths around obstacles](AlgorithmAnalysis/DynamicProgramming/GridPaths.lean#L172), [Maximum reward grid path](AlgorithmAnalysis/DynamicProgramming/GridPaths.lean#L173)
  * **[Exact change and cutting](docs/algorithms.md#exact-change-and-cutting)** · [Minimum cost exact fill](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L115), [Coin change](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L139), [Rod cutting](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L160)
  * **[Matrix chains](docs/algorithms.md#matrix-chains)** · [Matrix-chain multiplication order](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219)
  * **[Packing and partition](docs/algorithms.md#packing-and-partition)** · [0/1 knapsack](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43), [Subset sum](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L46), [Equal partition](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L49), [Two-processor scheduling](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L240), [Subset sum by convolution](AlgorithmAnalysis/Advanced/Convolution.lean#L23), [Knapsack by value scaling](AlgorithmAnalysis/Advanced/ScaledPacking.lean#L103), [First-fit decreasing](AlgorithmAnalysis/Advanced/FirstFit.lean#L18)
  * **[Scheduling intervals](docs/algorithms.md#scheduling-intervals)** · [Earliest finish first](AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L25), [Interval partitioning](AlgorithmAnalysis/DynamicProgramming/Rooms.lean#L199), [Weighted interval scheduling](AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L151)
  * **[Deadlines and parallel machines](docs/algorithms.md#deadlines-and-parallel-machines)** · [Earliest due date](AlgorithmAnalysis/Advanced/DueDates.lean#L66), [List scheduling](AlgorithmAnalysis/Advanced/Scheduling.lean#L42)
  * **[Covering and clustering](docs/algorithms.md#covering-and-clustering)** · [Weighted greedy set cover](AlgorithmAnalysis/Advanced/SetCover.lean#L47), [Farthest-first centers](AlgorithmAnalysis/Advanced/Centers.lean#L27)
  * **[Monotone matrix search](docs/algorithms.md#monotone-matrix-search)** · [SMAWK row minima](AlgorithmAnalysis/Advanced/Smawk.lean#L223)
  * **[Linear optimization and separation](docs/algorithms.md#linear-optimization-and-separation)** · [Randomized incremental linear optimization](AlgorithmAnalysis/Advanced/Incremental.lean#L144), [Klee–Minty simplex path](AlgorithmAnalysis/Advanced/PivotCube.lean#L199), [Primal and dual linear programming certificates](AlgorithmAnalysis/Advanced/Duality.lean#L40), [Central cut ellipsoids](AlgorithmAnalysis/Advanced/Ellipsoid.lean#L193)
  * **[Optimal play](docs/algorithms.md#optimal-play)** · [Removal game](AlgorithmAnalysis/DynamicProgramming/Removal.lean#L57)
  * **[Backtracking](docs/algorithms.md#backtracking)** · [Permutation search](AlgorithmAnalysis/Core/Permute.lean#L109), [Finite domain search](AlgorithmAnalysis/Core/Assign.lean#L69), [Constraint satisfaction](AlgorithmAnalysis/Core/Constraints.lean#L58), [Binary constraints](AlgorithmAnalysis/Core/Constraints.lean#L165), [N-queens](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L248), [Tower of Hanoi](AlgorithmAnalysis/Advanced/Hanoi.lean#L26)

* **[Arithmetic and transforms](docs/algorithms.md#arithmetic-and-transforms)**
  * **[Fibonacci numbers](docs/algorithms.md#fibonacci-numbers)** · [Recursive Fibonacci](AlgorithmAnalysis/Advanced/Tables.lean#L14), [Iterative Fibonacci](AlgorithmAnalysis/Advanced/Tables.lean#L48), [Fibonacci by fast doubling](AlgorithmAnalysis/Arithmetic/Fibonacci.lean#L61)
  * **[Greatest common divisors](docs/algorithms.md#greatest-common-divisors)** · [Euclidean algorithm](AlgorithmAnalysis/Arithmetic/Euclid.lean#L20)
  * **[Exponentiation](docs/algorithms.md#exponentiation)** · [Repeated multiplication](AlgorithmAnalysis/Arithmetic/Power.lean#L21), [Exponentiation by squaring](AlgorithmAnalysis/Arithmetic/Power.lean#L37)
  * **[Binomial coefficients](docs/algorithms.md#binomial-coefficients)** · [Pascal row prefix](AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L58), [Pascal dependency rectangle](AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L89)
  * **[Integer products and primality](docs/algorithms.md#integer-products-and-primality)** · [Karatsuba multiplication](AlgorithmAnalysis/Advanced/Karatsuba.lean#L25), [Karatsuba bit cells](AlgorithmAnalysis/Advanced/BinaryProduct.lean#L116), [Miller–Rabin](AlgorithmAnalysis/Advanced/Primality.lean#L360)
  * **[Matrix products](docs/algorithms.md#matrix-products)** · [Strassen multiplication](AlgorithmAnalysis/Advanced/Strassen.lean#L52), [Freivalds matrix verification](AlgorithmAnalysis/Advanced/Freivalds.lean#L87)
  * **[Polynomials and transforms](docs/algorithms.md#polynomials-and-transforms)** · [Radix-2 FFT](AlgorithmAnalysis/Advanced/Butterfly.lean#L33), [Polynomial identity testing](AlgorithmAnalysis/Advanced/Identity.lean#L18)

* **[Geometry and spatial search](docs/algorithms.md#geometry-and-spatial-search)**
  * **[Distances and nearest neighbors](docs/algorithms.md#distances-and-nearest-neighbors)** · [Closest pair by merging and grid rebuilding](AlgorithmAnalysis/Advanced/Closest.lean#L284), [Nearest neighbor in a k-d tree](AlgorithmAnalysis/Advanced/KDTree.lean#L117), [Discrete Fréchet distance](AlgorithmAnalysis/Advanced/Frechet.lean#L26)
  * **[Hulls and enclosures](docs/algorithms.md#hulls-and-enclosures)** · [Minimum enclosing disk](AlgorithmAnalysis/Advanced/Disk.lean#L149), [Jarvis march, Graham scan and Chan’s algorithm](AlgorithmAnalysis/Advanced/PlanarHull.lean#L295), [Maximum perimeter in convex order](AlgorithmAnalysis/Advanced/Polygon.lean#L112)
  * **[Intersections and triangulations](docs/algorithms.md#intersections-and-triangulations)** · [Sweep line for segment intersections](AlgorithmAnalysis/Advanced/Sweep.lean#L137), [Delaunay conflict lists](AlgorithmAnalysis/Advanced/Delaunay.lean#L23), [Euclidean funnel through a triangle corridor](AlgorithmAnalysis/Advanced/Funnel.lean#L299)
  * **[Geometric approximation](docs/algorithms.md#geometric-approximation)** · [Shifting unit squares](AlgorithmAnalysis/Advanced/Shifts.lean#L94), [Random sign projection](AlgorithmAnalysis/Advanced/Projection.lean#L122)

* **[Streaming and online algorithms](docs/algorithms.md#streaming-and-online-algorithms)**
  * **[Stream summaries](docs/algorithms.md#stream-summaries)** · [MinHash](AlgorithmAnalysis/Advanced/MinHash.lean#L54), [Bottom-k distinct counting](AlgorithmAnalysis/Advanced/Bottom.lean#L298), [Count-Min sketch](AlgorithmAnalysis/Advanced/Hashing.lean#L113), [Boyer–Moore majority vote](AlgorithmAnalysis/Sequences/Majority.lean#L58), [Misra–Gries frequent items](AlgorithmAnalysis/Advanced/Counters.lean#L29)
  * **[Sampling](docs/algorithms.md#sampling)** · [Reservoir sampling](AlgorithmAnalysis/Advanced/Reservoir.lean#L16), [Alias sampling](AlgorithmAnalysis/Advanced/Alias.lean#L221)
  * **[Online decisions and caching](docs/algorithms.md#online-decisions-and-caching)** · [Exponential weights](AlgorithmAnalysis/Advanced/Weights.lean#L65), [LRU and optimal paging](AlgorithmAnalysis/Advanced/Paging.lean#L22)

* **[Reusable analysis](docs/algorithms.md#reusable-analysis)**
  * **[Recurrences and repeated work](docs/algorithms.md#recurrences-and-repeated-work)** · [Measured fold](AlgorithmAnalysis/Core/Cost.lean#L94), [Batch evaluation](AlgorithmAnalysis/Core/Cost.lean#L118), [Measured existential test](AlgorithmAnalysis/Core/Predicates.lean#L15), [Measured filtering](AlgorithmAnalysis/Core/Predicates.lean#L19), [Finite set filtering](AlgorithmAnalysis/Core/Finite.lean#L17), [Table construction](AlgorithmAnalysis/Core/Tabulate.lean#L61), [Rectangular table construction](AlgorithmAnalysis/Core/Tabulate.lean#L69), [First match](AlgorithmAnalysis/Core/Eliminate.lean#L18), [Shrinking passes](AlgorithmAnalysis/Core/Eliminate.lean#L45), [Choosing by cost bound](AlgorithmAnalysis/Core/Choice.lean#L17), [Divide and conquer](AlgorithmAnalysis/Core/Divide.lean#L26), [Layered dynamic programming](AlgorithmAnalysis/Core/Tabulate.lean#L84), [Tables with earlier entries](AlgorithmAnalysis/Core/History.lean#L17), [Topological table](AlgorithmAnalysis/Graphs/Paths/Topological.lean#L37), [Minimum feasible candidate](AlgorithmAnalysis/Core/Minimize.lean#L25), [Interval dynamic programming](AlgorithmAnalysis/DynamicProgramming/Intervals.lean#L38), [Suffix grid](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L34), [Parametric search](AlgorithmAnalysis/Core/Parametric.lean#L26)
  * **[Generic graph scans](docs/algorithms.md#generic-graph-scans)** · [Worklist expansion](AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L37), [Label setting](AlgorithmAnalysis/Graphs/Rules/Setting.lean#L55), [Priority scan on the real RAM](AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18)
  * **[Joint costs and alternatives](docs/algorithms.md#joint-costs-and-alternatives)** · [Linear repricing](AlgorithmAnalysis/Core/Joint.lean#L85), [RAM instruction prices](AlgorithmAnalysis/RAM/Charges.lean#L27), [Pareto pruning](AlgorithmAnalysis/Profile/Basic.lean#L74), [Sequential composition](AlgorithmAnalysis/Profile/Outcomes.lean#L135)
  * **[Scalar tests and price optimization](docs/algorithms.md#scalar-tests-and-price-optimization)** · [Symmetric chain decomposition](AlgorithmAnalysis/Profile/Tests/Box.lean#L163), [Box comparison](AlgorithmAnalysis/Profile/Prices/Compile.lean#L24), [Least chain price](AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L102), [Block price compilation](AlgorithmAnalysis/Profile/Prices/Blocks.lean#L178), [Affordable chain partition](AlgorithmAnalysis/Profile/Optimization/Partition.lean#L157), [Minimum price ceiling](AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L71), [Minimum test count](AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L76)
  * **[Finite transition systems](docs/algorithms.md#finite-transition-systems)** · [Frontier iteration](AlgorithmAnalysis/Profile/Systems/Iteration.lean#L186), [Per-state classification](AlgorithmAnalysis/Profile/Systems/Queries.lean#L120), [Per-coordinate peak](AlgorithmAnalysis/Profile/Systems/Queries.lean#L155)

## Using the library

Use [`AlgorithmAnalysis.Core`](AlgorithmAnalysis/Core.lean) to prove a postcondition and a bound on a function. Choose [`AlgorithmAnalysis.Profile`](AlgorithmAnalysis/Profile.lean) to compare possible costs across executions, or [`AlgorithmAnalysis.RAM`](AlgorithmAnalysis/RAM.lean) to count instructions. The [source map](AlgorithmAnalysis/) shows which modules to import for a particular problem. The [library guide](docs/analysis.md) gives Lake setup and worked proofs.

A value `x : Measured u α` records an answer and a charge in unit `u`. The assertion `x.Ensures b P` means `x.cost ≤ b ∧ P x.value`. For example, charge one unit per call to any accumulator update.

```lean
import AlgorithmAnalysis.Core

open AlgorithmAnalysis

inductive Visit | entry

example {α σ : Type} (step : σ → α → σ) (s : σ) (xs : List α) :
    (Measured.count Visit step s xs).Ensures xs.length
      (fun out => out = xs.foldl step s) := by
  rw [Measured.count_exact]
  exact ⟨le_rfl, rfl⟩
```

[`Joint`](AlgorithmAnalysis/Core/Joint.lean) retains separate event counts. The [client](scripts/Client.lean) counts tests and successful records, proves the result, and derives a linear bound for every fixed pair of prices. The [graph example](scripts/Example.lean) proves an ordered batch of reachability answers for an arbitrary vertex type.

## Joint costs of algorithms

Suppose one execution reads two records and another writes two. Neither budget covers a run that reads one and writes one. Yet any nonnegative linear prices $u,v$ satisfy

$$
u+v\le\max(2u,2v).
$$

Paying only for the first event of each kind separates the mixed run from both alternatives. The [paper](docs/paper/main.pdf) asks how many scalar tests suffice to recognize such failures and how large their values must be.

![Chains of the grid with coordinates from zero through two. At ceilings four, five and six, the least numbers of tests are five, four and three.](docs/figures/budgets.svg)

*Each point is a possible cost vector. One price can distinguish every point of a chain from all budgets that fail to cover it. Colors and symbols group points assigned to the same price. The [grid example](AlgorithmAnalysis/Profile/Optimization/Square.lean) gives the exact tradeoff between the number of tests and the largest price for this box.*

## Results

| Question | Result |
| --- | --- |
| Which costs can be discarded? | [Maximal outcomes](AlgorithmAnalysis/Profile/Outcomes.lean) preserve the comparisons available after every result-dependent continuation. |
| How many scalar tests suffice? | The [width](AlgorithmAnalysis/Profile/Tests/Probes.lean) of the finite order is necessary and sufficient. On boxes, [middle-rank points](AlgorithmAnalysis/Profile/Prices/Compile.lean) index an optimal family with diminishing returns. |
| What does a chain cost? | The [least normalized price](AlgorithmAnalysis/Profile/Prices/Minimum.lean) is a sum of one-coordinate functions, even when competing prices may couple coordinates. [Exact search](AlgorithmAnalysis/Profile/Optimization/Optimize.lean) optimizes either the ceiling or the test count at a fixed value of the other. |
| When is a price forced to be positional? | For a price with diminishing returns exposing a point at every rank, the minimum span is the volume of the box minus one. [Equality](AlgorithmAnalysis/Profile/Prices/Positional.lean) forces a mixed-radix reading up to an additive constant. |
| Can local checks certify all maximal costs? | [Ranked certificates](AlgorithmAnalysis/Profile/Systems/Certificates.lean) verify both upper bounds and their attainment. [Finite-state queries](AlgorithmAnalysis/Profile/Systems/Queries.lean) distinguish unreachable exits, finite peaks and unbounded cost. |

The [complexity tables](docs/complexity.md) and [application results](docs/results.md) give separate cost models for RAM programs, comparisons, queue operations, table cells and search tests. An event count omits operations outside its specified unit.

## Prior work

The [literature review](docs/prior-work.md) relates the mathematical results to chain decompositions, Pareto reduction, scalarization and resource analysis. It compares the examples with verified algorithms in Lean, Isabelle, Coq and Why3. The [Nagamochi and Ibaraki development](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da) is the source of the [RAM and heap](AlgorithmAnalysis/RAM/) and of the [cut programs](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean). The graph-level proofs for those programs live in that project.

## Verification

```bash
lake exe cache get
lake build
bash scripts/test.sh
lake env lake comparator --config=Palomar/comparator.json
lake env lake comparator --config=Palomar/Applications/comparator.json
```

The [verification guide](docs/verification.md) explains the checks, dependencies and scope. The [Challenge](Palomar/Challenge.lean) states the main results independently. The [Solution](Palomar/Solution.lean) proves them from the library. The [metadata](Palomar/formalization.yaml) maps each target to the article. The [application package](Palomar/Applications/) covers selected results from the companion. Only the independent challenge statements use proof placeholders.

## Layout

[Directory guide](docs/layout.md) · [Complexity tables](docs/complexity.md) · [Proof and source links](docs/algorithms.md) · [Theorem index](docs/theorems.md) · [Manuscript sources](docs/paper/README.md) · [Checks](scripts/test.sh)

## Credits

The-Anh Vu-Le maintains the project. OpenAI Codex assisted with formalization, tests, literature review and manuscripts. [Credits](docs/CREDITS.md) and [NOTICE](NOTICE) identify the upstream sources and the scope of the local proofs.

## License

[Apache 2.0](LICENSE)
