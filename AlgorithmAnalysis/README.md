# AlgorithmAnalysis source map

[Algorithms by problem](../docs/algorithms.md) · [Reading and exercises](../docs/roadmap.md) · [Complexity tables](../docs/complexity.md) · [How to use the library](../docs/analysis.md) · [Worked examples](../examples/)

Each directory has a matching Lean file that exports the subject. For example, `import AlgorithmAnalysis.Sequences` gives the sequence algorithms. Use `import AlgorithmAnalysis.Sequences.Ordering` for comparison sorting or `import AlgorithmAnalysis` for the whole library.

## Choose a cost model

| Import under `AlgorithmAnalysis` | Use it when | First example |
| --- | --- | --- |
| [`Core`](Core.lean) | You have a value and a cost. Compose functions, count several events, amortize work or prove a recurrence. | [Early exit](../examples/EarlyExit.lean) |
| [`Profile`](Profile.lean) | Different runs can give different costs. Compare alternative budgets, price events or analyze finite systems. | [Alternative budgets](../examples/Budgets.lean) |
| [`RAM`](RAM.lean) | You want to count the instructions of a program that uses registers, arrays and loops. | [Array copy](../examples/ArrayCopy.lean) |

[Core](Core/) and [RAM](RAM/) are independent. [Profile](Profile/) uses Core. None imports a graph algorithm. A client imports the rules it uses and supplies the problem-specific invariant.

## Find an algorithm

* [Graphs](Graphs/) groups algorithms by the question they answer. Start with [traversal](Graphs/Traversal/), [weighted paths](Graphs/Paths/), [forests](Graphs/Forests/) [cuts](Graphs/Cuts/) or [flows](Graphs/Flow/). [Graph rules](Graphs/Rules/) support custom queries and scans.
* [Data structures](DataStructures/) covers linked lists, queues, [array deques](DataStructures/Deque.lean), search trees, [binary heaps](DataStructures/BinaryHeap.lean) and [range queries](../examples/RangeSums.lean). For repeated queries, compare [range selection](../examples/RankQueries.lean), [offline distinct counts](../examples/DistinctCounts.lean) and [subtree sums](DataStructures/SubtreeIndex.lean). For tree walks, compare [traversals](DataStructures/Traversal.lean) with [postorder diameter](DataStructures/TreeMetrics.lean).
* [Sequences](Sequences/) covers boundary search, sorting, selection, frequency queries, strings, subarrays and [prefix codes](Sequences/Coding/). The [text search example](../examples/TextSearch.lean) compares dictionary lookups, string sorting, pattern matching and suffix queries. [Rotations](Sequences/BurrowsWheeler.lean) use the order of whole words.
* [Dynamic programming](DynamicProgramming/) covers suffix grids, binomial coefficients, [coin change](DynamicProgramming/Change.lean), rod cutting, matrix chains, [packing](../examples/Knapsack.lean) and interval scheduling. [Subset tables](../examples/SubsetTables.lean) encode a set as a mask. [Monotone tables](../examples/MonotoneTables.lean) restrict the candidates for a minimum.
* [Arithmetic](Arithmetic/) gives [Euclid’s algorithm](Arithmetic/Euclid.lean), [binary powering](Arithmetic/Power.lean), [Fibonacci doubling](Arithmetic/Fibonacci.lean), [sieves](../examples/Divisibility.lean), [linear systems](../examples/LinearSystems.lean) and [recurrence discovery](../examples/Recurrences.lean). See [arithmetic and transforms](../docs/algorithms.md#arithmetic-and-transforms) for matrix products and Fourier transforms.
* [Spatial search](../docs/algorithms.md#geometry-and-spatial-search) includes [closest pair](Advanced/Closest.lean), [k-d trees](Advanced/KDTree.lean), [lattice polygons](../examples/LatticePoints.lean) and [rotating calipers](Advanced/Calipers.lean). The [streaming catalog](../docs/algorithms.md#streaming-and-online-algorithms) covers [majority voting](Sequences/Majority.lean), [frequent items](Advanced/Counters.lean) and sampling.

To import an algorithm, follow the link to its Lean file. Replace the slashes in the repository path with dots and omit `.lean`. For example, [Kahn's queue](Advanced/Indegree.lean) uses `import AlgorithmAnalysis.Advanced.Indegree`. The [directory guide](../docs/layout.md) lists representations and import paths. The [theorem index](../docs/theorems.md) links each statement to its declaration.
