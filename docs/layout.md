# Directory guide

[Examples](../examples/) · [Import and use](analysis.md) · [Algorithms by problem](algorithms.md) · [Complexity tables](complexity.md) · [Results](results.md) · [Theorem index](theorems.md)

## Choose an import

[`AlgorithmAnalysis`](../AlgorithmAnalysis.lean) exports the whole library. A directory and its matching Lean file share a name. For example, [`Graphs.Paths`](../AlgorithmAnalysis/Graphs/Paths.lean) exports the modules under [`Graphs/Paths/`](../AlgorithmAnalysis/Graphs/Paths/). To import a specific algorithm, take its file path from the [catalog](algorithms.md), replace slashes with dots and omit `.lean`.

### Reusable proof rules

* [`AlgorithmAnalysis.Core`](../AlgorithmAnalysis/Core.lean) works with arbitrary input and result types.
  * [Cost](../AlgorithmAnalysis/Core/Cost.lean), [Choice](../AlgorithmAnalysis/Core/Choice.lean) and [Joint](../AlgorithmAnalysis/Core/Joint.lean) compose counts, choose between budgets and retain separate counters.
  * [Divide](../AlgorithmAnalysis/Core/Divide.lean), [Tabulate](../AlgorithmAnalysis/Core/Tabulate.lean), [Ledger](../AlgorithmAnalysis/Core/Ledger.lean) and [Complexity](../AlgorithmAnalysis/Core/Complexity.lean) handle recurrences, potentials and asymptotics.
  * [Predicates](../AlgorithmAnalysis/Core/Predicates.lean), [Finite](../AlgorithmAnalysis/Core/Finite.lean) and [Eliminate](../AlgorithmAnalysis/Core/Eliminate.lean) account for list and set tests or repeated passes with decreasing input size.
  * [History](../AlgorithmAnalysis/Core/History.lean) and [Minimize](../AlgorithmAnalysis/Core/Minimize.lean) let a table entry use earlier entries and choose the best feasible candidate.
  * [Permute](../AlgorithmAnalysis/Core/Permute.lean) and [Constraints](../AlgorithmAnalysis/Core/Constraints.lean) support exhaustive search with verified pruning.
* [`AlgorithmAnalysis.Profile`](../AlgorithmAnalysis/Profile.lean) uses Core to analyze multiple outcomes. Read [Tests](../AlgorithmAnalysis/Profile/Tests/) for scalar comparisons, [Prices](../AlgorithmAnalysis/Profile/Prices/) for their size, [Optimization](../AlgorithmAnalysis/Profile/Optimization/) for tradeoffs and [Systems](../AlgorithmAnalysis/Profile/Systems/) for finite transition systems. [Work](../AlgorithmAnalysis/Profile/Work.lean) counts the operations needed to compute a summary.
* [`AlgorithmAnalysis.RAM`](../AlgorithmAnalysis/RAM.lean) provides a separate [machine model](../AlgorithmAnalysis/RAM/) with registers, arrays, loops, expression prices and a [hollow heap](../AlgorithmAnalysis/RAM/HollowHeap/).
* [`AlgorithmAnalysis.Graphs.Rules`](../AlgorithmAnalysis/Graphs/Rules.lean) combines Core with graph interfaces for [edge lists](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean), [label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean) and [priority scans](../AlgorithmAnalysis/Graphs/Rules/Heap.lean).

## Find the implementation

| Subject import under `AlgorithmAnalysis` | Where to look |
| --- | --- |
| [`Graphs`](../AlgorithmAnalysis/Graphs.lean) | The [graph directory guide](../AlgorithmAnalysis/Graphs/) groups traversal, paths, forests, cuts, flow, matching, constraints and tours. [Topological tables](../AlgorithmAnalysis/Graphs/Paths/Topological.lean) count paths and schedule jobs. [Forward chaining](../AlgorithmAnalysis/Graphs/Constraints/Forward.lean) gives the least closure used by the [Horn solver](../AlgorithmAnalysis/Graphs/Constraints/Horn.lean). [Checked](../AlgorithmAnalysis/Graphs/Checked.lean) handles unsuccessful certificates. |
| [`DataStructures`](../AlgorithmAnalysis/DataStructures.lean) | [Linked lists](../AlgorithmAnalysis/DataStructures/LinkedList.lean), [queues](../AlgorithmAnalysis/DataStructures/Queue.lean), [array deques](../AlgorithmAnalysis/DataStructures/Deque.lean), [search trees](../AlgorithmAnalysis/DataStructures/SearchTree.lean), [height and diameter](../AlgorithmAnalysis/DataStructures/TreeMetrics.lean), [tries](../AlgorithmAnalysis/DataStructures/Trie.lean), [Fenwick trees](../AlgorithmAnalysis/DataStructures/Fenwick.lean), [sparse tables](../AlgorithmAnalysis/DataStructures/SparseTable.lean), [interval products](../AlgorithmAnalysis/DataStructures/RangeIndex.lean) and [binary heaps](../AlgorithmAnalysis/DataStructures/BinaryHeap.lean). |
| [`Sequences`](../AlgorithmAnalysis/Sequences.lean) | [Search, sorting, selection, strings and subarrays](../AlgorithmAnalysis/Sequences/). For sliding extrema, compare an [aggregate queue](../AlgorithmAnalysis/Sequences/Windows.lean) with a [monotone deque](../AlgorithmAnalysis/Sequences/MonotoneWindow.lean). Use [digit sorting](../examples/TextSearch.lean) for tagged string keys and [majority voting](../examples/Majority.lean) for a strict frequency threshold. Compare [array](../AlgorithmAnalysis/Sequences/ArrayHeapSort.lean) and [leftist](../AlgorithmAnalysis/Sequences/HeapSort.lean) heapsort. [Coding](../AlgorithmAnalysis/Sequences/Coding/) includes Huffman codes and run-length encoding. |
| [`Arithmetic`](../AlgorithmAnalysis/Arithmetic.lean) | [Euclid’s algorithm](../AlgorithmAnalysis/Arithmetic/Euclid.lean), [monoid powers](../AlgorithmAnalysis/Arithmetic/Power.lean) and [fast doubling](../AlgorithmAnalysis/Arithmetic/Fibonacci.lean). |
| [`DynamicProgramming`](../AlgorithmAnalysis/DynamicProgramming.lean) | [Recurrences](../AlgorithmAnalysis/DynamicProgramming/) for alignments, grid paths, binomial coefficients, exact change, cutting, matrix chains, packing and scheduling. Compare [ordered and unordered payments](../AlgorithmAnalysis/DynamicProgramming/Change.lean) or [whole and fractional loads](../examples/Knapsack.lean). [Interval tables](../AlgorithmAnalysis/DynamicProgramming/Intervals.lean) support palindromes and optimal play. |

The [catalog](algorithms.md) and [textbook guide](roadmap.md) group related implementations across modules. For example, Kahn’s algorithm uses [repeated scans](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean) or [an indegree queue](../AlgorithmAnalysis/Advanced/Indegree.lean). A linked source path gives the import. For [`AlgorithmAnalysis/Advanced/Indegree.lean`](../AlgorithmAnalysis/Advanced/Indegree.lean), use `import AlgorithmAnalysis.Advanced.Indegree`. The [cost examples](../examples/Advanced.lean) apply results about selection, heaps, dynamic arrays and packing.

### How machine proofs depend on one another

The [priority scan](../AlgorithmAnalysis/Graphs/PriorityScan/) uses the RAM semantics and heap. [Prim](../AlgorithmAnalysis/Graphs/Forests/Prim/), [Dijkstra](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/) and [Stoer–Wagner](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/) share the scan infrastructure. The [Nagamochi–Ibaraki cut programs](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean) import the heap instructions. The [source comparison](verification.md#upstream-programs) checks the program text against a separately built paper development.

## Choosing a representation

* For a single measured output, use `Measured unit α`. For simultaneous counts use `Joint Event α`. For alternative outcomes and dependent continuations see [`Profile`](../AlgorithmAnalysis/Profile/Outcomes.lean).
* [`EdgeList.Edges n`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean) accepts ordered pairs of vertices in `Fin n`. `Bucket.Row n` is a function `Fin n → List (Fin n)`. `Bucket.Net n` supplies separate zero and unit rows. The [client guide](analysis.md#vertices-with-a-different-type) explains how to work with other vertex types.
* `Closure.Input n` is an optional integer matrix. `Flow.Mat n` is an integer matrix. The flow theorem requires nonnegative capacities and distinct terminals.
* `EdgeArray n m` stores endpoints and signed weights by edge ID. Trails use their direction. Deletion and forest searches use both endpoints.
* `Matching.Graph n` is Boolean adjacency. The coloring and cover specifications describe their treatment of loops and reverse orientations.
* `Engine.Network` exposes adjacency lists of arc IDs, real seeds, weights and destinations. `FlatArcs.Graph` describes flat arrays for Dijkstra and Stoer–Wagner. `Prim.Network` carries the hypotheses for maximum spanning forests.

## Read and check the proofs

* The [reading guide](paper/README.md) pairs the AMS papers with the Lean sources and references.
* [Palomar](../Palomar/) contains the general article's independent statements, proofs, comparator and alignment. [Palomar/Applications](../Palomar/Applications/) does the same for selected application results.
* [Verification](verification.md) explains the [scripts](../scripts/), [differential tests](../scripts/tests/) and [workflows](../.github/workflows/). The [credits](CREDITS.md) identify sources and contributions.
