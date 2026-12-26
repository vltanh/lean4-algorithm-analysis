# Algorithm Analysis in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-algorithm-analysis/actions/workflows/lean.yml?query=branch%3Amain)

Use AlgorithmAnalysis when you need to prove **what a procedure returns** and **how much work it can do**. You can reuse a verified algorithm, put a cost bound on your own Lean code, or compare execution budgets when different operations have different prices.

[Algorithms by problem](#algorithms-by-problem) · [Worked examples](examples/) · [Library guide](docs/analysis.md) · [AMS paper (PDF)](docs/paper/main.pdf) · [Applications (PDF)](docs/paper/supporting_results.pdf) · [LaTeX sources](docs/paper/) · [Results](docs/results.md)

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
| Verify my own function | [Charge one comparison at a time and prove an early-exit bound](examples/EarlyExit.lean) |
| Change prices without rerunning a proof | [Count tests and copies separately](examples/TwoCosts.lean) |
| Update an entry and query an interval | [Maximum subarray by scan or segment tree](examples/Intervals.lean) |
| Prove a dynamic program from its recurrence | [Compare the costs of a row and a single entry](examples/Layers.lean) |
| Find an optimum and measure the cost of finding it | [Coin change, rod cutting and matrix chains](examples/Planning.lean) |
| Test whether a run fits a choice of budgets | [Compare resource vectors and analyze a retry loop](examples/Budgets.lean) |

## Algorithms by problem

Follow **area → problem → algorithm**. Each algorithm links to its Lean definition. The [catalog](docs/algorithms.md) pairs the code with proofs, assumptions and cost units. A † marks a checked candidate and a ‡ marks a program whose graph proof is upstream.

* **[Graph algorithms](docs/algorithms.md#graph-algorithms)**
  * **[Traversal and reachability](docs/algorithms.md#traversal-and-reachability)** · [Depth-first search (DFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L198), [Breadth-first search (BFS)](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L199), [0–1 BFS](AlgorithmAnalysis/Graphs/Traversal/Bucket.lean#L33), [Indexed reachability](AlgorithmAnalysis/Graphs/Rules/Reachability.lean#L47), [Reachability from an edge list](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L86), [Batch reachability](AlgorithmAnalysis/Graphs/Rules/EdgeList.lean#L96), [Transitive closure](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L22)
  * **[Unweighted routes and metrics](docs/algorithms.md#unweighted-routes-and-metrics)** · [Shortest path by reverse BFS](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L41), [Shortest path membership](AlgorithmAnalysis/Graphs/Traversal/Routes.lean#L345), [Eccentricity](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L111), [Radius](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L115), [Diameter](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L114), [Center](AlgorithmAnalysis/Graphs/Traversal/Metrics.lean#L119)
  * **[Dependencies and directed cycles](docs/algorithms.md#dependencies-and-directed-cycles)** · [Cycle detection by reachability](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L41), [Kahn topological sort](AlgorithmAnalysis/Graphs/Traversal/Kahn.lean#L82), [DFS topological sort](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L37), [Transitive reduction](AlgorithmAnalysis/Graphs/Traversal/Reduction.lean#L20)
  * **[Components and separators](docs/algorithms.md#components-and-separators)** · [Connected components](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L34), [Kosaraju SCC](AlgorithmAnalysis/Graphs/Traversal/Postorder.lean#L469), [Tarjan SCC](AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean#L83)†, [Component ranks](AlgorithmAnalysis/Graphs/Applications/Implications.lean#L19), [Predecessor set ranks](AlgorithmAnalysis/Graphs/Traversal/Rank.lean#L64), [Bridges and articulation points by deletion](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L32), [Lowlink bridges, cut vertices and blocks](AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean#L53)†
  * **[Vertex peeling](docs/algorithms.md#vertex-peeling)** · [k-core](AlgorithmAnalysis/Graphs/Traversal/Core.lean#L64), [Core numbers](AlgorithmAnalysis/Graphs/Traversal/Core.lean#L79), [Degeneracy](AlgorithmAnalysis/Graphs/Traversal/Core.lean#L103)
  * **[Functional graphs and rooted trees](docs/algorithms.md#functional-graphs-and-rooted-trees)** · [Floyd cycle finding](AlgorithmAnalysis/Graphs/Traversal/Cycle.lean#L232), [Binary lifting](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L22), [Ancestor queries](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L27), [Lowest common ancestor (LCA)](AlgorithmAnalysis/Graphs/Traversal/Lifting.lean#L48)
  * **[Single source and multisource paths](docs/algorithms.md#single-source-and-multisource-paths)** · [Dijkstra with a hollow heap](AlgorithmAnalysis/Graphs/Engine/Dijkstra.lean#L18), [Dijkstra with seed costs](AlgorithmAnalysis/Graphs/Engine/Dual.lean#L101), [Dijkstra with a target](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [A* search](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L25), [Bellman–Ford](AlgorithmAnalysis/Graphs/Paths/Paths.lean#L109), [Priced Bellman–Ford](AlgorithmAnalysis/Graphs/Rules/Relaxation.lean#L48), [DAG shortest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L73), [DAG longest paths](AlgorithmAnalysis/Graphs/Paths/DAG.lean#L118), [Checking a shortest-path row](AlgorithmAnalysis/Graphs/Paths/Paths.lean#L24)
  * **[All pairs and reweighting](docs/algorithms.md#all-pairs-and-reweighting)** · [Floyd–Warshall closure](AlgorithmAnalysis/Graphs/Paths/Closure.lean#L84), [Floyd matrix machine](AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean#L112), [Johnson potentials](AlgorithmAnalysis/Graphs/Paths/Paths.lean#L117), [Johnson all-pairs paths](AlgorithmAnalysis/Graphs/Paths/AllPairs.lean#L41), [Johnson with ordered sets](AlgorithmAnalysis/Graphs/Paths/Paths.lean#L149)†
  * **[Bottlenecks and propagation](docs/algorithms.md#bottlenecks-and-propagation)** · [Widest paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L40), [Minimax paths](AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean#L45), [Minimax label setting](AlgorithmAnalysis/Graphs/Paths/Heuristic.lean#L127), [Maximum seed propagation](AlgorithmAnalysis/Graphs/Engine/Program.lean#L18)
  * **[Spanning trees and forests](docs/algorithms.md#spanning-trees-and-forests)** · [Prim](AlgorithmAnalysis/Graphs/Prim/Program.lean#L18), [Kruskal](AlgorithmAnalysis/Graphs/Forests/Forest.lean#L131), [Kruskal with union by size](AlgorithmAnalysis/Graphs/Forests/SortedForest.lean#L28), [Borůvka](AlgorithmAnalysis/Graphs/Forests/Boruvka.lean#L70)†
  * **[Global cuts and connectivity](docs/algorithms.md#global-cuts-and-connectivity)** · [Stoer–Wagner](AlgorithmAnalysis/Graphs/Engine/StoerWagner.lean#L11), [CAPFOREST](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L455)‡, [Nagamochi–Ibaraki min cut](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L459)‡, [Edge connectivity by contraction](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L424)‡, [Edge connectivity by doubling](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L444)‡, [Hybrid edge connectivity](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L472)‡, [Threshold connectivity](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L437)‡
  * **[Sparse cut certificates](docs/algorithms.md#sparse-cut-certificates)** · [Sparse subgraph construction](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L428)‡, [Simple graph prefix repair](AlgorithmAnalysis/Graphs/Prim/Repair.lean#L22), [Multigraph prefix repair](AlgorithmAnalysis/Graphs/Prim/Multi.lean#L21)
  * **[Maximum flow and terminal cuts](docs/algorithms.md#maximum-flow-and-terminal-cuts)** · [Edmonds–Karp](AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean#L121), [Layered shortest augmentation](AlgorithmAnalysis/Graphs/Flow/Flow.lean#L127)†, [Dinic](AlgorithmAnalysis/Graphs/Flow/Flow.lean#L128)†, [Push–relabel](AlgorithmAnalysis/Graphs/Flow/Flow.lean#L131)†, [Gomory–Hu pair queries](AlgorithmAnalysis/Graphs/Flow/CutTree.lean#L21)†
  * **[Matching and assignment](docs/algorithms.md#matching-and-assignment)** · [Greedy maximal matching](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L29), [Endpoint vertex cover](AlgorithmAnalysis/Graphs/Matching/Greedy.lean#L33), [Bipartite matching and minimum cover](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L59), [Hall assignment](AlgorithmAnalysis/Graphs/Matching/Bipartite.lean#L459), [Hopcroft–Karp](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L110)†, [Edmonds blossom](AlgorithmAnalysis/Graphs/Matching/Augment.lean#L82)†, [Hungarian assignment](AlgorithmAnalysis/Graphs/Matching/Assignment.lean#L42)†
  * **[Trails and tours](docs/algorithms.md#trails-and-tours)** · [Hierholzer Euler trail](AlgorithmAnalysis/Graphs/Applications/Tours.lean#L31), [Hamiltonian path](AlgorithmAnalysis/Graphs/Applications/Hamilton.lean#L22), [Hamiltonian cycle](AlgorithmAnalysis/Graphs/Applications/Hamilton.lean#L22)
  * **[Coloring and independent sets](docs/algorithms.md#coloring-and-independent-sets)** · [Bipartite coloring](AlgorithmAnalysis/Graphs/Applications/Implications.lean#L157), [First-fit coloring](AlgorithmAnalysis/Graphs/Applications/Coloring.lean#L49), [Exact k-coloring](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L32), [Chromatic number](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L52), [Maximal independent set](AlgorithmAnalysis/Graphs/Applications/Coloring.lean#L51), [Independence number](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L141), [Minimum vertex cover size](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L142)
  * **[Cliques and embeddings](docs/algorithms.md#cliques-and-embeddings)** · [Clique search](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L78), [Clique number](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L117), [Subgraph embedding](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L205), [Graph isomorphism](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L205)
  * **[Implications and satisfiability](docs/algorithms.md#implications-and-satisfiability)** · [2-SAT](AlgorithmAnalysis/Graphs/Applications/Implications.lean#L105), [Checking an implication model](AlgorithmAnalysis/Graphs/Applications/Applications.lean#L33)†, [Implication closure](AlgorithmAnalysis/Graphs/Applications/Implications.lean#L197), [Nearest satisfying model](AlgorithmAnalysis/Graphs/Applications/Implications.lean#L275)
* **[Search and ordering](docs/algorithms.md#search-and-ordering)**
  * **[Finding a boundary](docs/algorithms.md#finding-a-boundary)** · [Linear search](AlgorithmAnalysis/Core/Threshold.lean#L23), [Binary search](AlgorithmAnalysis/Core/Threshold.lean#L37), [Exponential search](AlgorithmAnalysis/Sequences/Boundary.lean#L21), [Lower bound](AlgorithmAnalysis/Sequences/Boundary.lean#L83), [Upper bound](AlgorithmAnalysis/Sequences/Boundary.lean#L86), [Equal range](AlgorithmAnalysis/Sequences/Boundary.lean#L128)
  * **[Batch frequencies](docs/algorithms.md#batch-frequencies)** · [Repeated scans](AlgorithmAnalysis/Sequences/Frequency.lean#L35), [Sort and search](AlgorithmAnalysis/Sequences/Frequency.lean#L83), [Choosing a frequency strategy](AlgorithmAnalysis/Sequences/Frequency.lean#L108)
  * **[Sorting by comparison](docs/algorithms.md#sorting-by-comparison)** · [Insertion sort](AlgorithmAnalysis/Sequences/Ordering.lean#L32), [Selection sort](AlgorithmAnalysis/Sequences/Ordering.lean#L517), [Bubble sort](AlgorithmAnalysis/Sequences/Ordering.lean#L518), [Mergesort](AlgorithmAnalysis/Sequences/Ordering.lean#L48), [Quicksort](AlgorithmAnalysis/Sequences/Ordering.lean#L83), [Leftist heapsort](AlgorithmAnalysis/Structures/Leftist.lean#L62)
  * **[Sorting by digits](docs/algorithms.md#sorting-by-digits)** · [Stable bucket distribution](AlgorithmAnalysis/Sequences/Radix.lean#L28), [LSD radix sort](AlgorithmAnalysis/Sequences/Radix.lean#L244)
  * **[Selection and extrema](docs/algorithms.md#selection-and-extrema)** · [Quickselect](AlgorithmAnalysis/Sequences/Selection.lean#L29), [Median](AlgorithmAnalysis/Sequences/Selection.lean#L31), [Pairwise minimum and maximum](AlgorithmAnalysis/Sequences/Selection.lean#L158)
* **[Sequences and strings](docs/algorithms.md#sequences-and-strings)**
  * **[Maximum subarray](docs/algorithms.md#maximum-subarray)** · [Kadane with an empty segment](AlgorithmAnalysis/Sequences/MaxSegment.lean#L66), [Kadane with a required entry](AlgorithmAnalysis/Sequences/MaxSegment.lean#L139), [Dynamic maximum subarray](AlgorithmAnalysis/Sequences/MaxSegment.lean#L252)
  * **[Subsequences and alignments](docs/algorithms.md#subsequences-and-alignments)** · [Longest increasing subsequence length](AlgorithmAnalysis/Sequences/Subsequence.lean#L33), [Longest common subsequence (LCS)](AlgorithmAnalysis/Dynamic/Grid.lean#L97), [Shortest common supersequence (SCS)](AlgorithmAnalysis/Dynamic/Grid.lean#L303), [Levenshtein edit distance](AlgorithmAnalysis/Dynamic/Grid.lean#L155)
  * **[Pattern matching](docs/algorithms.md#pattern-matching)** · [Failure table construction](AlgorithmAnalysis/Sequences/Pattern.lean#L50), [Knuth–Morris–Pratt (KMP)](AlgorithmAnalysis/Sequences/Pattern.lean#L59)
  * **[Prefix coding](docs/algorithms.md#prefix-coding)** · [Huffman by linear selection](AlgorithmAnalysis/Structures/Huffman.lean#L68), [Huffman with two queues](AlgorithmAnalysis/Structures/TwoQueue.lean#L41), [Huffman with presorting](AlgorithmAnalysis/Structures/TwoQueue.lean#L378), [Prefix code decoding](AlgorithmAnalysis/Structures/Huffman.lean#L42)
* **[Data structures](docs/algorithms.md#data-structures)**
  * **[Queues and counters](docs/algorithms.md#queues-and-counters)** · [FIFO queue from two stacks](AlgorithmAnalysis/Structures/Queue.lean#L45), [Binary counter](AlgorithmAnalysis/Structures/Queue.lean#L186)
  * **[Binary search trees](docs/algorithms.md#binary-search-trees)** · [Lookup](AlgorithmAnalysis/Structures/SearchTree.lean#L102), [Insertion](AlgorithmAnalysis/Structures/SearchTree.lean#L108), [Deletion](AlgorithmAnalysis/Structures/SearchTree.lean#L116), [Median rebuilding](AlgorithmAnalysis/Structures/SearchTree.lean#L42)
  * **[Segment trees](docs/algorithms.md#segment-trees)** · [Range products on a list](AlgorithmAnalysis/Structures/RangeIndex.lean#L30), [Segment tree construction](AlgorithmAnalysis/Structures/SegmentTree.lean#L41), [Point update](AlgorithmAnalysis/Structures/SegmentTree.lean#L47), [Range query](AlgorithmAnalysis/Structures/SegmentTree.lean#L55)
  * **[Priority queues](docs/algorithms.md#priority-queues)** · [Leftist heap meld](AlgorithmAnalysis/Structures/Leftist.lean#L44), [Leftist heap insertion](AlgorithmAnalysis/Structures/Leftist.lean#L53), [Leftist heap extract-min](AlgorithmAnalysis/Structures/Leftist.lean#L215), [Hollow heap insertion](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L129), [Hollow heap increase-key](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L134), [Hollow heap delete-max](AlgorithmAnalysis/Nagamochi1992/Programs/Code.lean#L181)
  * **[Disjoint sets](docs/algorithms.md#disjoint-sets)** · [Find](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L32), [Union by size](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L37), [Path compression](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L449), [Incremental connectivity](AlgorithmAnalysis/Graphs/Forests/Disjoint.lean#L43)
* **[Optimization and constraint solving](docs/algorithms.md#optimization-and-constraint-solving)**
  * **[Binomial coefficients](docs/algorithms.md#binomial-coefficients)** · [Pascal row prefix](AlgorithmAnalysis/Dynamic/Pascal.lean#L58), [Pascal dependency rectangle](AlgorithmAnalysis/Dynamic/Pascal.lean#L89)
  * **[Exact change and cutting](docs/algorithms.md#exact-change-and-cutting)** · [Minimum cost exact fill](AlgorithmAnalysis/Dynamic/Cutting.lean#L115), [Coin change](AlgorithmAnalysis/Dynamic/Cutting.lean#L139), [Rod cutting](AlgorithmAnalysis/Dynamic/Cutting.lean#L160)
  * **[Matrix chains](docs/algorithms.md#matrix-chains)** · [Matrix-chain multiplication order](AlgorithmAnalysis/Dynamic/MatrixChain.lean#L219)
  * **[Packing and partition](docs/algorithms.md#packing-and-partition)** · [0/1 knapsack](AlgorithmAnalysis/Dynamic/Packing.lean#L43), [Subset sum](AlgorithmAnalysis/Dynamic/Packing.lean#L46), [Equal partition](AlgorithmAnalysis/Dynamic/Packing.lean#L49), [Two-processor scheduling](AlgorithmAnalysis/Dynamic/Packing.lean#L240)
  * **[Scheduling intervals](docs/algorithms.md#scheduling-intervals)** · [Earliest finish first](AlgorithmAnalysis/Dynamic/Scheduling.lean#L25), [Weighted interval scheduling](AlgorithmAnalysis/Dynamic/Scheduling.lean#L151)
  * **[Backtracking](docs/algorithms.md#backtracking)** · [Permutation search](AlgorithmAnalysis/Core/Permute.lean#L109), [Finite domain search](AlgorithmAnalysis/Core/Assign.lean#L69), [Constraint satisfaction](AlgorithmAnalysis/Core/Constraints.lean#L58), [Binary constraints](AlgorithmAnalysis/Core/Constraints.lean#L165), [N-queens](AlgorithmAnalysis/Graphs/Applications/Constraints.lean#L248)
* **[Reusable analysis](docs/algorithms.md#reusable-analysis)**
  * **[Recurrences and repeated work](docs/algorithms.md#recurrences-and-repeated-work)** · [Measured fold](AlgorithmAnalysis/Core/Cost.lean#L94), [Batch evaluation](AlgorithmAnalysis/Core/Cost.lean#L118), [Choosing by cost bound](AlgorithmAnalysis/Core/Choice.lean#L17), [Divide and conquer](AlgorithmAnalysis/Core/Divide.lean#L26), [Layered dynamic programming](AlgorithmAnalysis/Core/Tabulate.lean#L38), [Tables with earlier entries](AlgorithmAnalysis/Core/History.lean#L17), [Minimum feasible candidate](AlgorithmAnalysis/Core/Minimize.lean#L25), [Suffix grid](AlgorithmAnalysis/Dynamic/Grid.lean#L34), [Parametric search](AlgorithmAnalysis/Core/Parametric.lean#L25)
  * **[Generic graph scans](docs/algorithms.md#generic-graph-scans)** · [Worklist expansion](AlgorithmAnalysis/Graphs/Rules/Expansion.lean#L37), [Label setting](AlgorithmAnalysis/Graphs/Rules/Setting.lean#L55), [Priority scan on the real RAM](AlgorithmAnalysis/Graphs/Engine/Program.lean#L18)
  * **[Joint costs and alternatives](docs/algorithms.md#joint-costs-and-alternatives)** · [Linear repricing](AlgorithmAnalysis/Core/Joint.lean#L73), [RAM instruction prices](AlgorithmAnalysis/Graphs/Prim/Charges.lean#L27), [Pareto pruning](AlgorithmAnalysis/Profile/Basic.lean#L74), [Sequential composition](AlgorithmAnalysis/Profile/Outcomes.lean#L134)
  * **[Scalar tests and price optimization](docs/algorithms.md#scalar-tests-and-price-optimization)** · [Symmetric chain decomposition](AlgorithmAnalysis/Profile/Box.lean#L163), [Box comparison](AlgorithmAnalysis/Profile/Compile.lean#L24), [Least chain price](AlgorithmAnalysis/Profile/Tariffs.lean#L102), [Block price compilation](AlgorithmAnalysis/Profile/Blocks.lean#L178), [Affordable chain partition](AlgorithmAnalysis/Profile/Partition.lean#L157), [Minimum price ceiling](AlgorithmAnalysis/Profile/Optimize.lean#L71), [Minimum test count](AlgorithmAnalysis/Profile/Optimize.lean#L76)
  * **[Finite transition systems](docs/algorithms.md#finite-transition-systems)** · [Frontier iteration](AlgorithmAnalysis/Profile/Iteration.lean#L186), [Per-state classification](AlgorithmAnalysis/Profile/Queries.lean#L120), [Per-coordinate peak](AlgorithmAnalysis/Profile/Queries.lean#L155)

## Using the library

Import [`AlgorithmAnalysis.Core`](AlgorithmAnalysis/Core.lean) for arbitrary inputs, outputs and event types. Import [`AlgorithmAnalysis.Graphs.Rules`](AlgorithmAnalysis/Graphs/Rules.lean) for graph representations and scan rules, or [`AlgorithmAnalysis`](AlgorithmAnalysis.lean) for the full library. [Choose a subject import](docs/layout.md#choose-an-import) to work with graphs, sequences, data structures or dynamic programming. The [guide](docs/analysis.md) includes Lake setup, examples and proof patterns.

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

*Each point is a possible cost vector. One price can distinguish every point of a chain from all budgets that fail to cover it. Colors and symbols group points assigned to the same price. The [grid example](AlgorithmAnalysis/Profile/Square.lean) gives the exact tradeoff between the number of tests and the largest price for this box.*

## Results

| Question | Result |
| --- | --- |
| Which costs can be discarded? | [Maximal outcomes](AlgorithmAnalysis/Profile/Outcomes.lean) preserve the comparisons available after every result-dependent continuation. |
| How many scalar tests suffice? | The [width](AlgorithmAnalysis/Profile/Probes.lean) of the finite order is necessary and sufficient. On boxes, [middle-rank points](AlgorithmAnalysis/Profile/Compile.lean) index an optimal family with diminishing returns. |
| What does a chain cost? | The [least normalized price](AlgorithmAnalysis/Profile/Minimum.lean) is a sum of one-coordinate functions, even when competing prices may couple coordinates. [Exact search](AlgorithmAnalysis/Profile/Optimize.lean) optimizes either the ceiling or the test count at a fixed value of the other. |
| When is a price forced to be positional? | For a price with diminishing returns exposing a point at every rank, the minimum span is the volume of the box minus one. [Equality](AlgorithmAnalysis/Profile/Positional.lean) forces a mixed-radix reading up to an additive constant. |
| Can local checks certify all maximal costs? | [Ranked certificates](AlgorithmAnalysis/Profile/Certificates.lean) verify both upper bounds and their attainment. [Finite-state queries](AlgorithmAnalysis/Profile/Queries.lean) distinguish unreachable exits, finite peaks and unbounded cost. |

The [application results](docs/results.md) give separate cost models for RAM programs, comparisons, queue operations, table cells and search tests. An event count omits operations outside its specified unit.

## Prior work

The [literature review](docs/prior-work.md) relates the mathematical results to chain decompositions, Pareto reduction, scalarization and resource analysis. It compares the examples with verified algorithms in Lean, Isabelle, Coq and Why3. The [Nagamochi and Ibaraki development](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da) supplies the real RAM, hollow heap and cut programs.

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

[Directory guide](docs/layout.md) · [Proof and source links](docs/algorithms.md) · [Theorem index](docs/theorems.md) · [Manuscript sources](docs/paper/README.md) · [Checks](scripts/test.sh)

## Credits

The-Anh Vu-Le maintains the project. OpenAI Codex assisted with formalization, tests, literature review and manuscripts. [Credits](docs/CREDITS.md) and [NOTICE](NOTICE) identify the upstream sources and the scope of the local proofs.

## License

[Apache 2.0](LICENSE)
