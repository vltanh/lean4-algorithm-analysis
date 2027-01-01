# Algorithm Analysis in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml?query=branch%3Amain)

Use AlgorithmAnalysis when you need to prove **what a procedure returns** and **how much work it can do**. You can reuse a verified algorithm, put a cost bound on your own Lean code, or compare execution budgets when different operations have different prices.

[Algorithms by problem](#algorithms-by-problem) · [Complexity results](#complexity-results) · [Source tree](AlgorithmAnalysis/) · [Worked examples](examples/) · [Library guide](docs/analysis.md) · [AMS paper (PDF)](docs/paper/main.pdf) · [Applications (PDF)](docs/paper/supporting_results.pdf) · [LaTeX sources](docs/paper/) · [Results](docs/results.md)

## Advanced algorithms

The [130-target roadmap](docs/roadmap.md) tracks six phases from classical data structures through approximation algorithms. In the stated models, **130 proved, 0 partial, 0 open**. Each row separates the original question from the Lean result and links to its proof. The [complexity tables](docs/complexity.md#advanced-algorithms) specify the counted operations.

* [Median of medians](AlgorithmAnalysis/Advanced/Five.lean) takes at most $30n-3$ comparisons on distinct keys in the groups-of-five model, including all small-instance comparisons.
* [Red–black updates](AlgorithmAnalysis/Advanced/RedBlack.lean) take at most two insertion rotations or three deletion rotations. Both bounds are attained. For [AVL shapes](AlgorithmAnalysis/Advanced/Alternating.lean), interleaving reinsertions can force logarithmically many rotations on every deletion.
* [Splaying in sorted order](AlgorithmAnalysis/Advanced/Sequential.lean) takes at most $5.5n-1$ rotations on every nonempty starting shape, even though a single access can take $n-1$.
* [Static range minima](AlgorithmAnalysis/Advanced/StaticMin.lean) use one word per block prefix. A cached query reads at most thirteen entries, including key comparisons. The same index answers lowest common ancestor queries on a DFS Euler tour.
* [Hirschberg reconstruction](AlgorithmAnalysis/Advanced/Hirschberg.lean) returns an actual longest common subsequence in at most $4mn$ cell evaluations and split comparisons. Three score buffers of $n+1$ entries suffice.
* [Bottom-k](AlgorithmAnalysis/Advanced/Bottom.lean) gives an unbiased count estimate with exact relative variance $(N-k+1)/(N(k-2))$ for $N\ge k\ge 3$ and independent uniform continuous hashes.
* [Two-pass pairing heaps](AlgorithmAnalysis/Advanced/Pairing.lean) can move from zero to $k$ links at the next delete-min after $k$ one-link decreases. Mixed operations have logarithmic amortized link bounds. The [Xu–Tarjan preprint](https://arxiv.org/abs/2612.27212v1) defers its tight decrease-key proof. The audit in row 50 identifies what the published inequalities yield.
* [Link–cut trees](AlgorithmAnalysis/Advanced/DynamicPath.lean) use at most $10\lfloor\log_2 n\rfloor+5$ amortized rotations and path edits per primitive with stable handles and cached path aggregates.
* [Dinic](AlgorithmAnalysis/Advanced/Blocking.lean) uses at most $n-1$ successful phases. [Push–relabel](AlgorithmAnalysis/Advanced/Discharge.lean) handles arbitrary live vertices. The [cut-value tree](AlgorithmAnalysis/Advanced/CutValues.lean) represents every undirected pairwise minimum-cut value with exactly $n-1$ flow calls.
* [A* with reopening](AlgorithmAnalysis/Advanced/Reopening.lean) can expand non-goal vertices $3\cdot 2^n-2$ times on a graph with $2n+2$ vertices, even with arbitrarily small additive heuristic error.
* [Dantzig’s simplex rule](AlgorithmAnalysis/Advanced/PivotCube.lean) visits all $2^d$ bases of a Klee–Minty cube in dimension $d$.
* [Kasai’s scan](AlgorithmAnalysis/Advanced/Kasai.lean) uses at most $2n$ character comparisons even when the output entries sum to $n(n-1)/2$.
* [Exact nearest-neighbor search](AlgorithmAnalysis/Advanced/KDTree.lean) can visit every node of a perfect planar tree with distinct point coordinates under split-plane pruning.
* A $k+1$ state NFA can require [exactly $2^k$ DFA states](AlgorithmAnalysis/Advanced/Determinization.lean). A single suffix distinguishes any two different histories.
* The same [four-vertex network](AlgorithmAnalysis/Advanced/FlowChoice.lean) admits both two and $2U$ successful augmentations. On [eight vertices](AlgorithmAnalysis/Advanced/InfiniteFlow.lean) every augmentation can be legal while the limiting flow has value below 3 and the maximum is 30.
* [Freivalds verification](AlgorithmAnalysis/Advanced/Freivalds.lean) works over arbitrary rings. Exactly $3rn^2$ scalar products suffice for false acceptance probability at most $2^{-r}$.
* [Random sign projections](AlgorithmAnalysis/Advanced/Projection.lean) preserve all pairwise squared distances up to relative error $\varepsilon$ except with probability at most $n(n-1)e^{-k\varepsilon^2/8}$.
* [Random hyperplane rounding](AlgorithmAnalysis/Advanced/Hyperplane.lean) has an edgewise approximation constant in $[0.87856720578,0.87856720579)$. The proof separates the angular sampling law from the relaxation error.
* [Incremental optimization](AlgorithmAnalysis/Advanced/Incremental.lean) bounds the expected number of linear constraint tests in fixed dimension. [Minimum enclosing disks](AlgorithmAnalysis/Advanced/Disk.lean) need at most $16(n-1)$ expected containment tests with the stated constant-size base oracle.
* [Blossom search](AlgorithmAnalysis/Advanced/Blossom.lean) proves maximum matching by growing alternating forests and shrinking even ears. Exhaustion certifies optimality, including on nonbipartite graphs.
* [Bloom queries](AlgorithmAnalysis/Advanced/Bloom.lean) stop at the first miss. Averaging the conditional powers of occupancy gives both false positives and the mean number of probes.

**Scope.** The catalog includes executable algorithms, mathematical recurrences, relational runs and reductions with explicit oracle costs. For example, [negative-weight shortest paths](AlgorithmAnalysis/Advanced/ScalePaths.lean) assume a randomized separator and nonnegative distance routine. The [funnel](AlgorithmAnalysis/Advanced/Funnel.lean) takes local geometric clipping data. [Hash-table probes](AlgorithmAnalysis/Advanced/Probing.lean) use a stationary queue model.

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
| [Kahn topological sort](AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82) | $O(n^2)$ | Source tests in the list implementation. Each test can scan adjacency lists. | [Bound](AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L58) · [Attainment](AlgorithmAnalysis/Graphs/Traversal/Elimination.lean#L92) |
| [Kosaraju SCC](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469) | $O(n+M)$ | DFS requests in both passes. Excludes transpose construction. | [Exact](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L506) |
| [Dijkstra](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19) | $O(1+M+n\log n)$ | Real RAM instructions from flat nonnegative arcs, including loading. | [Upper bound](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L106) |
| [Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110) | $O(nM)$ | Relaxation attempts in the signed passes. Excludes propagation. | [Exact](AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L124) |
| [Floyd–Warshall](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112) | $O(n^3)$ | Matrix machine instructions on a signed input. | [Exact](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L156) |
| [Prim](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18) | $O(1+M+n\log n)$ | Real RAM instructions for a maximum forest on symmetric lists. | [Upper bound](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L215) |
| [Kruskal](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28) | $O(m(1+\log m+\log n))$ | Key comparisons and parent reads for union by size. | [Upper bound](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L84) |
| [Stoer–Wagner](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13) | $O(nM+n^2\log n)$ | Real RAM instructions on symmetric nonnegative capacities, $n\ge 2$. | [Upper bound](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L92) |
| [Edmonds–Karp](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122) | $O(An)$ | Successful augmentations. Excludes path searches. | [Upper bound](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L124) |
| [Binary search](AlgorithmAnalysis/Core/Threshold.lean#L37) | $O(\log(n+1))$ | Probes of a monotone predicate in a range of length $n$. | [Bound](AlgorithmAnalysis/Core/Threshold.lean#L77) · [Attainment](AlgorithmAnalysis/Core/Threshold.lean#L108) |
| [Insertion sort](AlgorithmAnalysis/Sequences/Ordering.lean#L27) | $O(n^2)$ | Key comparisons. Strictly decreasing input attains the bound. | [Bound](AlgorithmAnalysis/Sequences/Ordering.lean#L117) · [Attainment](AlgorithmAnalysis/Sequences/Ordering.lean#L283) |
| [Mergesort](AlgorithmAnalysis/Sequences/Ordering.lean#L43) | $O(n\log n)$ | Key comparisons across merges. | [Upper bound](AlgorithmAnalysis/Sequences/Ordering.lean#L378) |
| [Quicksort](AlgorithmAnalysis/Sequences/Ordering.lean#L78) | $O(n^2)$ | Key comparisons with the first pivot. Nondecreasing input attains the bound. | [Bound](AlgorithmAnalysis/Sequences/Ordering.lean#L201) · [Attainment](AlgorithmAnalysis/Sequences/Ordering.lean#L305) |
| [Kadane](AlgorithmAnalysis/Sequences/MaxSegment.lean#L66) | $O(n)$ | Comparisons allowing the empty segment. | [Exact](AlgorithmAnalysis/Sequences/MaxSegment.lean#L81) |
| [LCS](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L103) | $O(mn)$ | Interior cells for sequences of lengths $m,n$. | [Exact](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L117) |
| [KMP](AlgorithmAnalysis/Sequences/Pattern.lean#L59) | $O(m+n)$ | Symbol comparisons including preprocessing. | [Bound](AlgorithmAnalysis/Sequences/Pattern.lean#L566) · [Attainment](AlgorithmAnalysis/Sequences/Pattern.lean#L574) |
| [Segment tree query](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55) | $O(h)$ | Joins for a half-open interval on $2^h$ leaves. | [Sharp maximum](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L272) |
| [Matrix chain](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219) | $O(n^3)$ | Split trials to plan a product of $n$ matrices. Excludes matrix arithmetic. | [Exact](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L223) |
| [0/1 knapsack](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43) | $O(n(c+1))$ | Table cells for $n$ items at capacity $c$. | [Exact](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L111) |

## Algorithms by problem

Follow **area → problem → algorithm**. Each algorithm links to its Lean definition. The [catalog](docs/algorithms.md) pairs the code with proofs and assumptions. A † marks a checked candidate and a ‡ marks a program whose graph proof is upstream.

* **[Graph algorithms](docs/algorithms.md#graph-algorithms)**
  * **[Traversal and reachability](docs/algorithms.md#traversal-and-reachability)** · [Depth-first search (DFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L202), [Breadth-first search (BFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L203), [0–1 BFS](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L37), [Indexed reachability](AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L47), [Reachability from an edge list](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L86), [Batch reachability](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L96), [Transitive closure](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)
  * **[Unweighted routes and metrics](docs/algorithms.md#unweighted-routes-and-metrics)** · [Shortest path by reverse BFS](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L42), [Shortest path membership](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L346), [Eccentricity](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L113), [Radius](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L117), [Diameter](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L116), [Center](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L121)
  * **[Dependencies and directed cycles](docs/algorithms.md#dependencies-and-directed-cycles)** · [Cycle detection by reachability](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L18), [Kahn topological sort](AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82), [DFS topological sort](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L37), [Transitive reduction](AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L20)
  * **[Components and separators](docs/algorithms.md#components-and-separators)** · [Connected components](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L34), [Kosaraju SCC](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469), [Tarjan SCC](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L79)†, [Component ranks](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L19), [Predecessor set ranks](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L64), [Bridges and articulation points by deletion](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L32), [Lowlink bridges, cut vertices and blocks](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L77)†
  * **[Vertex peeling](docs/algorithms.md#vertex-peeling)** · [k-core](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L64), [Core numbers](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L79), [Degeneracy](AlgorithmAnalysis/Graphs/Traversal/Peeling.lean#L103)
  * **[Functional graphs and rooted trees](docs/algorithms.md#functional-graphs-and-rooted-trees)** · [Floyd cycle finding](AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L232), [Binary lifting](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L22), [Ancestor queries](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L27), [Lowest common ancestor (LCA)](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L48)
  * **[Single source and multisource paths](docs/algorithms.md#single-source-and-multisource-paths)** · [Dijkstra with a hollow heap](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean#L19), [Dijkstra with seed costs](AlgorithmAnalysis/Graphs/Paths/Dijkstra/Dual.lean#L11), [Dijkstra with a target](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [A* search](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L110), [Priced Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Relaxation.lean#L81), [DAG shortest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L73), [DAG longest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L118), [Checking a shortest-path row](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L25)
  * **[All pairs and reweighting](docs/algorithms.md#all-pairs-and-reweighting)** · [Floyd–Warshall closure](AlgorithmAnalysis/Graphs/Paths/Closure.lean#L83), [Floyd matrix machine](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112), [Johnson potentials](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L118), [Johnson all-pairs paths](AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L41), [Johnson with ordered sets](AlgorithmAnalysis/Graphs/Paths/Certificates.lean#L150)†
  * **[Bottlenecks and propagation](docs/algorithms.md#bottlenecks-and-propagation)** · [Widest paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L41), [Minimax paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L46), [Minimax label setting](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L127), [Maximum seed propagation](AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18)
  * **[Spanning trees and forests](docs/algorithms.md#spanning-trees-and-forests)** · [Prim](AlgorithmAnalysis/Graphs/Forests/Prim/Program.lean#L18), [Kruskal](AlgorithmAnalysis/Graphs/Forests/Kruskal.lean#L130), [Kruskal with union by size](AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean#L28), [Borůvka](AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L71)†
  * **[Global cuts and connectivity](docs/algorithms.md#global-cuts-and-connectivity)** · [Stoer–Wagner](AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean#L13), [CAPFOREST](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L365)‡, [Nagamochi–Ibaraki min cut](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L369)‡, [Edge connectivity by contraction](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L334)‡, [Edge connectivity by doubling](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L354)‡, [Hybrid edge connectivity](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L382)‡, [Threshold connectivity](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L347)‡
  * **[Sparse cut certificates](docs/algorithms.md#sparse-cut-certificates)** · [Sparse subgraph construction](AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean#L338)‡, [Simple graph prefix repair](AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean#L22), [Multigraph prefix repair](AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean#L21)
  * **[Maximum flow and terminal cuts](docs/algorithms.md#maximum-flow-and-terminal-cuts)** · [Edmonds–Karp](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L122), [Layered shortest augmentation](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L129)†, [Dinic](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L130)†, [Push–relabel](AlgorithmAnalysis/Graphs/Flow/Residual.lean#L133)†, [Gomory–Hu pair queries](AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L21)†
  * **[Matching and assignment](docs/algorithms.md#matching-and-assignment)** · [Greedy maximal matching](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L29), [Endpoint vertex cover](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L33), [Bipartite matching and minimum cover](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L59), [Hall assignment](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L459), [Hopcroft–Karp](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L110)†, [Edmonds blossom](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L82)†, [Hungarian assignment](AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L44)†
  * **[Trails and tours](docs/algorithms.md#trails-and-tours)** · [Hierholzer Euler trail](AlgorithmAnalysis/Graphs/Tours/Euler.lean#L32), [Hamiltonian path](AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22), [Hamiltonian cycle](AlgorithmAnalysis/Graphs/Tours/Hamilton.lean#L22)
  * **[Coloring and independent sets](docs/algorithms.md#coloring-and-independent-sets)** · [Bipartite coloring](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L157), [First-fit coloring](AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L49), [Exact k-coloring](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L32), [Chromatic number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L52), [Maximal independent set](AlgorithmAnalysis/Graphs/Constraints/Coloring.lean#L51), [Independence number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L141), [Minimum vertex cover size](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L142)
  * **[Cliques and embeddings](docs/algorithms.md#cliques-and-embeddings)** · [Clique search](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L78), [Clique number](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L117), [Subgraph embedding](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205), [Graph isomorphism](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L205)
  * **[Implications and satisfiability](docs/algorithms.md#implications-and-satisfiability)** · [2-SAT](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L105), [Checking an implication model](AlgorithmAnalysis/Graphs/Constraints/Models.lean#L32)†, [Implication closure](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L197), [Nearest satisfying model](AlgorithmAnalysis/Graphs/Constraints/Implications.lean#L275)
* **[Search and ordering](docs/algorithms.md#search-and-ordering)**
  * **[Finding a boundary](docs/algorithms.md#finding-a-boundary)** · [Linear search](AlgorithmAnalysis/Core/Threshold.lean#L23), [Binary search](AlgorithmAnalysis/Core/Threshold.lean#L37), [Exponential search](AlgorithmAnalysis/Sequences/Boundary.lean#L21), [Lower bound](AlgorithmAnalysis/Sequences/Boundary.lean#L83), [Upper bound](AlgorithmAnalysis/Sequences/Boundary.lean#L86), [Equal range](AlgorithmAnalysis/Sequences/Boundary.lean#L128)
  * **[Batch frequencies](docs/algorithms.md#batch-frequencies)** · [Repeated scans](AlgorithmAnalysis/Sequences/Frequency.lean#L35), [Sort and search](AlgorithmAnalysis/Sequences/Frequency.lean#L83), [Choosing a frequency strategy](AlgorithmAnalysis/Sequences/Frequency.lean#L108)
  * **[Sorting by comparison](docs/algorithms.md#sorting-by-comparison)** · [Insertion sort](AlgorithmAnalysis/Sequences/Ordering.lean#L27), [Selection sort](AlgorithmAnalysis/Sequences/Ordering.lean#L502), [Bubble sort](AlgorithmAnalysis/Sequences/Ordering.lean#L503), [Mergesort](AlgorithmAnalysis/Sequences/Ordering.lean#L43), [Quicksort](AlgorithmAnalysis/Sequences/Ordering.lean#L78), [Leftist heapsort](AlgorithmAnalysis/Sequences/HeapSort.lean#L13)
  * **[Sorting by digits](docs/algorithms.md#sorting-by-digits)** · [Stable bucket distribution](AlgorithmAnalysis/Sequences/Radix.lean#L28), [LSD radix sort](AlgorithmAnalysis/Sequences/Radix.lean#L244)
  * **[Selection and extrema](docs/algorithms.md#selection-and-extrema)** · [Quickselect](AlgorithmAnalysis/Sequences/Selection.lean#L29), [Median](AlgorithmAnalysis/Sequences/Selection.lean#L31), [Pairwise minimum and maximum](AlgorithmAnalysis/Sequences/Selection.lean#L158)
* **[Sequences and strings](docs/algorithms.md#sequences-and-strings)**
  * **[Maximum subarray](docs/algorithms.md#maximum-subarray)** · [Kadane with an empty segment](AlgorithmAnalysis/Sequences/MaxSegment.lean#L66), [Kadane with a required entry](AlgorithmAnalysis/Sequences/MaxSegment.lean#L139), [Dynamic maximum subarray](AlgorithmAnalysis/Sequences/MaxSegment.lean#L252)
  * **[Subsequences and alignments](docs/algorithms.md#subsequences-and-alignments)** · [Longest increasing subsequence length](AlgorithmAnalysis/Sequences/Subsequence.lean#L33), [Longest common subsequence (LCS)](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L103), [Shortest common supersequence (SCS)](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L309), [Levenshtein edit distance](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L161)
  * **[Pattern matching](docs/algorithms.md#pattern-matching)** · [Failure table construction](AlgorithmAnalysis/Sequences/Pattern.lean#L50), [Knuth–Morris–Pratt (KMP)](AlgorithmAnalysis/Sequences/Pattern.lean#L59)
  * **[Prefix coding](docs/algorithms.md#prefix-coding)** · [Huffman by linear selection](AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L98), [Huffman with two queues](AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L41), [Huffman with presorting](AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean#L378), [Prefix code decoding](AlgorithmAnalysis/Sequences/Coding/Huffman.lean#L42)
* **[Data structures](docs/algorithms.md#data-structures)**
  * **[Queues and counters](docs/algorithms.md#queues-and-counters)** · [FIFO queue from two stacks](AlgorithmAnalysis/DataStructures/Queue.lean#L45), [Binary counter](AlgorithmAnalysis/DataStructures/Queue.lean#L186)
  * **[Binary search trees](docs/algorithms.md#binary-search-trees)** · [Lookup](AlgorithmAnalysis/DataStructures/SearchTree.lean#L102), [Insertion](AlgorithmAnalysis/DataStructures/SearchTree.lean#L108), [Deletion](AlgorithmAnalysis/DataStructures/SearchTree.lean#L116), [Median rebuilding](AlgorithmAnalysis/DataStructures/SearchTree.lean#L42)
  * **[Segment trees](docs/algorithms.md#segment-trees)** · [Range products on a list](AlgorithmAnalysis/DataStructures/RangeIndex.lean#L30), [Segment tree construction](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L41), [Point update](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47), [Range query](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L55)
  * **[Priority queues](docs/algorithms.md#priority-queues)** · [Leftist heap meld](AlgorithmAnalysis/DataStructures/Leftist.lean#L46), [Leftist heap insertion](AlgorithmAnalysis/DataStructures/Leftist.lean#L55), [Leftist heap extract-min](AlgorithmAnalysis/DataStructures/Leftist.lean#L215), [Hollow heap insertion](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L38), [Hollow heap increase-key](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L43), [Hollow heap delete-max](AlgorithmAnalysis/RAM/HollowHeap/Program.lean#L90)
  * **[Disjoint sets](docs/algorithms.md#disjoint-sets)** · [Find](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L33), [Union by size](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L38), [Path compression](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L450), [Incremental connectivity](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L44)
* **[Optimization and constraint solving](docs/algorithms.md#optimization-and-constraint-solving)**
  * **[Binomial coefficients](docs/algorithms.md#binomial-coefficients)** · [Pascal row prefix](AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L58), [Pascal dependency rectangle](AlgorithmAnalysis/DynamicProgramming/Pascal.lean#L89)
  * **[Exact change and cutting](docs/algorithms.md#exact-change-and-cutting)** · [Minimum cost exact fill](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L115), [Coin change](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L139), [Rod cutting](AlgorithmAnalysis/DynamicProgramming/Cutting.lean#L160)
  * **[Matrix chains](docs/algorithms.md#matrix-chains)** · [Matrix-chain multiplication order](AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean#L219)
  * **[Packing and partition](docs/algorithms.md#packing-and-partition)** · [0/1 knapsack](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L43), [Subset sum](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L46), [Equal partition](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L49), [Two-processor scheduling](AlgorithmAnalysis/DynamicProgramming/Packing.lean#L240)
  * **[Scheduling intervals](docs/algorithms.md#scheduling-intervals)** · [Earliest finish first](AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L25), [Weighted interval scheduling](AlgorithmAnalysis/DynamicProgramming/Scheduling.lean#L151)
  * **[Backtracking](docs/algorithms.md#backtracking)** · [Permutation search](AlgorithmAnalysis/Core/Permute.lean#L109), [Finite domain search](AlgorithmAnalysis/Core/Assign.lean#L69), [Constraint satisfaction](AlgorithmAnalysis/Core/Constraints.lean#L58), [Binary constraints](AlgorithmAnalysis/Core/Constraints.lean#L165), [N-queens](AlgorithmAnalysis/Graphs/Constraints/Exact.lean#L248)
* **[Reusable analysis](docs/algorithms.md#reusable-analysis)**
  * **[Recurrences and repeated work](docs/algorithms.md#recurrences-and-repeated-work)** · [Measured fold](AlgorithmAnalysis/Core/Cost.lean#L94), [Batch evaluation](AlgorithmAnalysis/Core/Cost.lean#L118), [Measured existential test](AlgorithmAnalysis/Core/Predicates.lean#L15), [Measured filtering](AlgorithmAnalysis/Core/Predicates.lean#L19), [Finite set filtering](AlgorithmAnalysis/Core/Finite.lean#L17), [Table construction](AlgorithmAnalysis/Core/Tabulate.lean#L61), [Rectangular table construction](AlgorithmAnalysis/Core/Tabulate.lean#L69), [First match](AlgorithmAnalysis/Core/Eliminate.lean#L18), [Shrinking passes](AlgorithmAnalysis/Core/Eliminate.lean#L45), [Choosing by cost bound](AlgorithmAnalysis/Core/Choice.lean#L17), [Divide and conquer](AlgorithmAnalysis/Core/Divide.lean#L26), [Layered dynamic programming](AlgorithmAnalysis/Core/Tabulate.lean#L84), [Tables with earlier entries](AlgorithmAnalysis/Core/History.lean#L17), [Minimum feasible candidate](AlgorithmAnalysis/Core/Minimize.lean#L25), [Suffix grid](AlgorithmAnalysis/DynamicProgramming/Grid.lean#L34), [Parametric search](AlgorithmAnalysis/Core/Parametric.lean#L26)
  * **[Generic graph scans](docs/algorithms.md#generic-graph-scans)** · [Worklist expansion](AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L37), [Label setting](AlgorithmAnalysis/Graphs/Rules/Setting.lean#L55), [Priority scan on the real RAM](AlgorithmAnalysis/Graphs/PriorityScan/Program.lean#L18)
  * **[Joint costs and alternatives](docs/algorithms.md#joint-costs-and-alternatives)** · [Linear repricing](AlgorithmAnalysis/Core/Joint.lean#L85), [RAM instruction prices](AlgorithmAnalysis/RAM/Charges.lean#L27), [Pareto pruning](AlgorithmAnalysis/Profile/Basic.lean#L74), [Sequential composition](AlgorithmAnalysis/Profile/Outcomes.lean#L135)
  * **[Scalar tests and price optimization](docs/algorithms.md#scalar-tests-and-price-optimization)** · [Symmetric chain decomposition](AlgorithmAnalysis/Profile/Tests/Box.lean#L163), [Box comparison](AlgorithmAnalysis/Profile/Prices/Compile.lean#L24), [Least chain price](AlgorithmAnalysis/Profile/Prices/Tariffs.lean#L102), [Block price compilation](AlgorithmAnalysis/Profile/Prices/Blocks.lean#L178), [Affordable chain partition](AlgorithmAnalysis/Profile/Optimization/Partition.lean#L157), [Minimum price ceiling](AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L71), [Minimum test count](AlgorithmAnalysis/Profile/Optimization/Optimize.lean#L76)
  * **[Finite transition systems](docs/algorithms.md#finite-transition-systems)** · [Frontier iteration](AlgorithmAnalysis/Profile/Systems/Iteration.lean#L186), [Per-state classification](AlgorithmAnalysis/Profile/Systems/Queries.lean#L120), [Per-coordinate peak](AlgorithmAnalysis/Profile/Systems/Queries.lean#L155)
* **[Advanced algorithms](docs/algorithms.md#advanced-algorithms)**
  * **[Automata and reductions](docs/algorithms.md#automata-and-reductions)** · [Binary suffix determinization](AlgorithmAnalysis/Advanced/Determinization.lean#L14), [DFA equivalence](AlgorithmAnalysis/Advanced/Product.lean#L116), [One tape simulation](AlgorithmAnalysis/Advanced/Tape.lean#L29), [Independent set from three literals](AlgorithmAnalysis/Advanced/Clauses.lean#L19), [Vertex cover to subset sum](AlgorithmAnalysis/Advanced/CoverSum.lean#L14), [Three colors from three literals](AlgorithmAnalysis/Advanced/Coloring.lean#L27), [Three peg Hanoi](AlgorithmAnalysis/Advanced/Hanoi.lean#L26)
  * **[Decomposition and tables](docs/algorithms.md#decomposition-and-tables)** · [Karatsuba multiplication](AlgorithmAnalysis/Advanced/Karatsuba.lean#L25), [Karatsuba bit cells](AlgorithmAnalysis/Advanced/BinaryProduct.lean#L116), [Recursive Fibonacci](AlgorithmAnalysis/Advanced/Tables.lean#L14), [Two entry Fibonacci table](AlgorithmAnalysis/Advanced/Tables.lean#L48), [Word segmentation](AlgorithmAnalysis/Advanced/Breaks.lean#L73), [Tree independent set](AlgorithmAnalysis/Advanced/Tables.lean#L80), [Line breaking](AlgorithmAnalysis/Advanced/Breaks.lean#L56), [Radix two FFT](AlgorithmAnalysis/Advanced/Butterfly.lean#L33), [Strassen multiplication](AlgorithmAnalysis/Advanced/Strassen.lean#L52), [Discrete Frechet distance](AlgorithmAnalysis/Advanced/Frechet.lean#L26)
  * **[Amortization and sharing](docs/algorithms.md#amortization-and-sharing)** · [Doubling arrays](AlgorithmAnalysis/Advanced/Amortized.lean#L14), [Binomial heap insertion](AlgorithmAnalysis/Advanced/Amortized.lean#L107), [Persistent range products](AlgorithmAnalysis/DataStructures/SegmentTree.lean#L47)
  * **[Finite sample bounds](docs/algorithms.md#finite-sample-bounds)** · [Freivalds verification](AlgorithmAnalysis/Advanced/Freivalds.lean#L87), [Bloom filter lookup](AlgorithmAnalysis/Advanced/Bloom.lean#L17), [Chained lookup](AlgorithmAnalysis/Advanced/Hashing.lean#L33), [Two level perfect hashing](AlgorithmAnalysis/Advanced/PerfectHash.lean#L229), [Count Min sketch](AlgorithmAnalysis/Advanced/Hashing.lean#L113)
  * **[Search and optimization](docs/algorithms.md#search-and-optimization)** · [Ford Fulkerson path choice](AlgorithmAnalysis/Advanced/FlowChoice.lean#L27), [Hop limited shortest walks](AlgorithmAnalysis/Advanced/Layered.lean#L44), [Regular language constrained BFS](AlgorithmAnalysis/Advanced/Product.lean#L24), [Primal dual LP certificates](AlgorithmAnalysis/Advanced/Duality.lean#L40), [Weighted vertex cover rounding](AlgorithmAnalysis/Advanced/Duality.lean#L65), [List scheduling](AlgorithmAnalysis/Advanced/Scheduling.lean#L42)
  * **[Selection and summaries](docs/algorithms.md#selection-and-summaries)** · [Uniform pivot Quicksort](AlgorithmAnalysis/Advanced/QuickMean.lean#L17), [Subset sum by convolution](AlgorithmAnalysis/Advanced/Convolution.lean#L23), [Wildcard correlations](AlgorithmAnalysis/Advanced/Convolution.lean#L52), [Batched wildcard FFT](AlgorithmAnalysis/Advanced/FastWildcard.lean#L159), [Rabin Karp verification](AlgorithmAnalysis/Advanced/Convolution.lean#L82), [Heavy light decomposition](AlgorithmAnalysis/Advanced/ChainQueries.lean#L133), [MinHash](AlgorithmAnalysis/Advanced/MinHash.lean#L54), [Misra Gries](AlgorithmAnalysis/Advanced/Counters.lean#L29), [Two table cuckoo lookup](AlgorithmAnalysis/Advanced/TwoTables.lean#L19)
  * **[Parsing and optimization](docs/algorithms.md#parsing-and-optimization)** · [CYK chart](AlgorithmAnalysis/Advanced/CYK.lean#L86), [Merge inversion count](AlgorithmAnalysis/Advanced/Inversions.lean#L97), [Held Karp tour](AlgorithmAnalysis/Advanced/HeldKarp.lean#L121), [Earliest due date](AlgorithmAnalysis/Advanced/DueDates.lean#L66), [Array heap construction](AlgorithmAnalysis/Advanced/HeapBuild.lean#L40), [Farthest first centers](AlgorithmAnalysis/Advanced/Centers.lean#L27), [Weighted Max Cut](AlgorithmAnalysis/Advanced/MaxCut.lean#L67)
  * **[Storage and matching](docs/algorithms.md#storage-and-matching)** · [Compact suffix tree](AlgorithmAnalysis/Advanced/SuffixIndex.lean#L20), [Bottom up red black trees](AlgorithmAnalysis/Advanced/RedBlack.lean#L206), [B tree lookup](AlgorithmAnalysis/Advanced/Blocks.lean#L37), [Gale Shapley proposals](AlgorithmAnalysis/Advanced/DeferredAcceptance.lean#L20)
  * **[Approximation and verification](docs/algorithms.md#approximation-and-verification)** · [Polynomial identity testing](AlgorithmAnalysis/Advanced/Identity.lean#L18), [Value scaled knapsack](AlgorithmAnalysis/Advanced/ScaledPacking.lean#L103)
  * **[Terminal separation](docs/algorithms.md#terminal-separation)** · [Minimum isolating cuts](AlgorithmAnalysis/Advanced/Isolation.lean#L157), [Multiway cut partition](AlgorithmAnalysis/Advanced/Multiway.lean#L44)
  * **[Sampling and contraction](docs/algorithms.md#sampling-and-contraction)** · [Uniform reservoir](AlgorithmAnalysis/Advanced/Reservoir.lean#L16), [Random contraction](AlgorithmAnalysis/Advanced/Contraction.lean#L93), [Boruvka edge scans](AlgorithmAnalysis/Advanced/Boruvka.lean#L62), [Nearest neighbor by split planes](AlgorithmAnalysis/Advanced/KDTree.lean#L117), [LRU and optimal paging](AlgorithmAnalysis/Advanced/Paging.lean#L22)
  * **[Sequence and packing bounds](docs/algorithms.md#sequence-and-packing-bounds)** · [Kasai longest common prefixes](AlgorithmAnalysis/Advanced/Kasai.lean#L87), [Weighted greedy set cover](AlgorithmAnalysis/Advanced/SetCover.lean#L47), [First fit decreasing](AlgorithmAnalysis/Advanced/FirstFit.lean#L18), [Nuts and bolts](AlgorithmAnalysis/Advanced/NutsBolts.lean#L144), [Groups of five](AlgorithmAnalysis/Advanced/Five.lean#L112), [FIFO relaxation on a positive DAG](AlgorithmAnalysis/Advanced/QueuePaths.lean#L79)
  * **[Automaton simulation](docs/algorithms.md#automaton-simulation)** · [Regular expression simulation](AlgorithmAnalysis/Advanced/Regex.lean#L283), [Dense van Emde Boas predecessor](AlgorithmAnalysis/Advanced/Universe.lean#L39), [Optimal binary search tree](AlgorithmAnalysis/Advanced/Knuth.lean#L160), [Exponential weights](AlgorithmAnalysis/Advanced/Weights.lean#L65), [Randomized MAX SAT rounding](AlgorithmAnalysis/Advanced/Rounding.lean#L132), [Shifting unit squares](AlgorithmAnalysis/Advanced/Shifts.lean#L94), [Irrational Ford Fulkerson](AlgorithmAnalysis/Advanced/InfiniteFlow.lean#L139), [Queued Kahn sorting](AlgorithmAnalysis/Advanced/Indegree.lean#L164), [Shortest residual augmentation](AlgorithmAnalysis/Advanced/Augment.lean#L79), [Indexed Edmonds Karp](AlgorithmAnalysis/Advanced/SparseFlow.lean#L128), [Exact alias sampling](AlgorithmAnalysis/Advanced/Alias.lean#L221), [Uniform Quickselect tails](AlgorithmAnalysis/Advanced/QuickTail.lean#L19), [Indexed binary clauses](AlgorithmAnalysis/Advanced/ImplicationIndex.lean#L130), [Doubling a metric spanning tree](AlgorithmAnalysis/Advanced/MetricTours.lean#L190), [Christofides tour guarantee](AlgorithmAnalysis/Advanced/MetricTours.lean#L119), [Klee Minty simplex path](AlgorithmAnalysis/Advanced/PivotCube.lean#L199), [Fractional cascading](AlgorithmAnalysis/Advanced/Cascade.lean#L252), [Path and cycle decomposition](AlgorithmAnalysis/Advanced/FlowPieces.lean#L204), [Treap insertion](AlgorithmAnalysis/Advanced/Treap.lean#L46), [Capped skip lists](AlgorithmAnalysis/Advanced/Skip.lean#L50), [Floyd Warshall loop orders](AlgorithmAnalysis/Advanced/LoopOrder.lean#L82), [A star with reopening](AlgorithmAnalysis/Advanced/Reopening.lean#L27), [Eager scapegoat rebuilding](AlgorithmAnalysis/Advanced/Rebuild.lean#L195), [Generic push and relabel](AlgorithmAnalysis/Advanced/Discharge.lean#L34), [All pairs cut values](AlgorithmAnalysis/Advanced/CutValues.lean#L253), [Distinct count by bottom k](AlgorithmAnalysis/Advanced/Bottom.lean#L298), [Dinic with current arcs](AlgorithmAnalysis/Advanced/Blocking.lean#L291), [Hirschberg reconstruction](AlgorithmAnalysis/Advanced/Hirschberg.lean#L165), [Hyperplane rounding](AlgorithmAnalysis/Advanced/Hyperplane.lean#L173), [Central cut ellipsoids](AlgorithmAnalysis/Advanced/Ellipsoid.lean#L193), [Random sign projection](AlgorithmAnalysis/Advanced/Projection.lean#L122), [Randomized incremental linear optimization](AlgorithmAnalysis/Advanced/Incremental.lean#L144), [Minimum enclosing disk](AlgorithmAnalysis/Advanced/Disk.lean#L149), [AVL rotations under mixed edits](AlgorithmAnalysis/Advanced/AVL.lean#L96), [Failure links and shared outputs](AlgorithmAnalysis/Advanced/Aho.lean#L227)
  * **[Ordered shortest paths](docs/algorithms.md#ordered-shortest-paths)** · [Johnson with a tournament priority queue](AlgorithmAnalysis/Advanced/Ordered.lean#L238)
  * **[Monotone matrix search](docs/algorithms.md#monotone-matrix-search)** · [SMAWK row minima](AlgorithmAnalysis/Advanced/Smawk.lean#L223), [Maximum perimeter in convex order](AlgorithmAnalysis/Advanced/Polygon.lean#L112)
  * **[Packed difference tables](docs/algorithms.md#packed-difference-tables)** · [Four Russians for LCS](AlgorithmAnalysis/Advanced/Strip.lean#L154)
  * **[Heap maintenance](docs/algorithms.md#heap-maintenance)** · [Marked Fibonacci heap roots](AlgorithmAnalysis/Advanced/FibHeap.lean#L274), [Full compression across mixed operations](AlgorithmAnalysis/Advanced/Compression.lean#L317)
  * **[Resampling](docs/algorithms.md#resampling)** · [Moser–Tardos on a finite product space](AlgorithmAnalysis/Advanced/Resample.lean#L293), [Floyd–Rivest sampled median](AlgorithmAnalysis/Advanced/SampleSelect.lean#L168)
  * **[Weighted matching](docs/algorithms.md#weighted-matching)** · [Dense Hungarian search](AlgorithmAnalysis/Advanced/Assignment.lean#L313)
  * **[Primal dual network design](docs/algorithms.md#primal-dual-network-design)** · [Simultaneous growth for Steiner forest](AlgorithmAnalysis/Advanced/Steiner.lean#L338)
  * **[Lowlinks](docs/algorithms.md#lowlinks)** · [One pass strong components](AlgorithmAnalysis/Advanced/Tarjan.lean#L338)
  * **[Unit networks](docs/algorithms.md#unit-networks)** · [Hopcroft and Karp](AlgorithmAnalysis/Advanced/UnitNetwork.lean#L119)
  * **[Sequential splaying](docs/algorithms.md#sequential-splaying)** · [Ascending scans by bottom up splaying](AlgorithmAnalysis/Advanced/Sequential.lean#L218)
  * **[Static range minima](docs/algorithms.md#static-range-minima)** · [Monotone masks and Euler minima](AlgorithmAnalysis/Advanced/StaticMin.lean#L181)
  * **[Integer predecessors](docs/algorithms.md#integer-predecessors)** · [Prefix dictionaries and sampled blocks](AlgorithmAnalysis/Advanced/FastTrie.lean#L168), [Wildcard fusion nodes](AlgorithmAnalysis/Advanced/Fusion.lean#L375)
  * **[Succinct indexes](docs/algorithms.md#succinct-indexes)** · [Rank and select with two directory levels](AlgorithmAnalysis/Advanced/Succinct.lean#L89)
  * **[Difference covers](docs/algorithms.md#difference-covers)** · [Skew suffix arrays](AlgorithmAnalysis/Advanced/Difference.lean#L346)
  * **[Undirected lowlinks](docs/algorithms.md#undirected-lowlinks)** · [Bridges articulation points and blocks](AlgorithmAnalysis/Advanced/CutsDFS.lean#L41)
  * **[Euler tour forests](docs/algorithms.md#euler-tour-forests)** · [Balanced dynamic Euler tours](AlgorithmAnalysis/Advanced/EulerTrees.lean#L75)
  * **[Nearest pairs](docs/algorithms.md#nearest-pairs)** · [Closest pair by merging and grid rebuilding](AlgorithmAnalysis/Advanced/Closest.lean#L284)
  * **[Sampled spanning forests](docs/algorithms.md#sampled-spanning-forests)** · [Karger Klein Tarjan](AlgorithmAnalysis/Advanced/SampleForest.lean#L434)
  * **[Segment events](docs/algorithms.md#segment-events)** · [Segment intersections by vertical sweep](AlgorithmAnalysis/Advanced/Sweep.lean#L137)
  * **[Incremental triangulation](docs/algorithms.md#incremental-triangulation)** · [Delaunay conflict lists](AlgorithmAnalysis/Advanced/Delaunay.lean#L23)
  * **[Supporting lines](docs/algorithms.md#supporting-lines)** · [Jarvis Graham and Chan](AlgorithmAnalysis/Advanced/PlanarHull.lean#L295)
  * **[Strong probable prime testing](docs/algorithms.md#strong-probable-prime-testing)** · [Miller Rabin](AlgorithmAnalysis/Advanced/Primality.lean#L360)
  * **[Balanced allocations](docs/algorithms.md#balanced-allocations)** · [Maximum load with one or two probes](AlgorithmAnalysis/Advanced/Choices.lean#L120)
  * **[High load hashing](docs/algorithms.md#high-load-hashing)** · [Ordinary probing and graveyard hashing](AlgorithmAnalysis/Advanced/Probing.lean#L19)
  * **[General matching](docs/algorithms.md#general-matching)** · [Edmonds search by shrinking even ears](AlgorithmAnalysis/Advanced/Blossom.lean#L568)
  * **[Preferred paths](docs/algorithms.md#preferred-paths)** · [Link cut trees by bottom up splaying](AlgorithmAnalysis/Advanced/DynamicPath.lean#L147)
  * **[Negative lengths](docs/algorithms.md#negative-lengths)** · [Scaling shortest paths with randomized separators](AlgorithmAnalysis/Advanced/ScalePaths.lean#L356)
  * **[Geodesics in a sleeve](docs/algorithms.md#geodesics-in-a-sleeve)** · [Euclidean funnel through a triangle corridor](AlgorithmAnalysis/Advanced/Funnel.lean#L299)
  * **[Standard two pass pairing heaps](docs/algorithms.md#standard-two-pass-pairing-heaps)** · [Deferred links in pairing heaps](AlgorithmAnalysis/Advanced/Pairing.lean#L88)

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
