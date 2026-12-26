# Directory guide

[Examples](../examples/) · [Import and use](analysis.md) · [Algorithms by problem](algorithms.md) · [Results](results.md) · [Theorem index](theorems.md)

## Choose an import

* [`AlgorithmAnalysis.Core`](../AlgorithmAnalysis/Core.lean) exports rules for proving results and costs independently of any algorithm or input representation.
  * [`Cost`](../AlgorithmAnalysis/Core/Cost.lean), [`Choice`](../AlgorithmAnalysis/Core/Choice.lean) and [`Joint`](../AlgorithmAnalysis/Core/Joint.lean) compose costs, choose between proved budgets and retain separate counters.
  * [`Divide`](../AlgorithmAnalysis/Core/Divide.lean), [`Tabulate`](../AlgorithmAnalysis/Core/Tabulate.lean), [`Ledger`](../AlgorithmAnalysis/Core/Ledger.lean) and [`Complexity`](../AlgorithmAnalysis/Core/Complexity.lean) support recurrences, potentials and asymptotics.
  * [`History`](../AlgorithmAnalysis/Core/History.lean) gives a step access to all earlier entries in a table. [`Minimize`](../AlgorithmAnalysis/Core/Minimize.lean) chooses a minimum among feasible candidates and counts trials.
  * [`AlgorithmAnalysis.Profile`](../AlgorithmAnalysis/Profile.lean) covers alternative outcomes, scalar tests, least prices and finite systems. [`Optimize`](../AlgorithmAnalysis/Profile/Optimize.lean) exports the optimizer for test budgets and price ceilings.
  * [`Permute`](../AlgorithmAnalysis/Core/Permute.lean) and [`Constraints`](../AlgorithmAnalysis/Core/Constraints.lean) support exhaustive search with verified pruning.
* [`AlgorithmAnalysis.Graphs.Rules`](../AlgorithmAnalysis/Graphs/Rules.lean) combines the core with graph rules, including [edge-list queries](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean), [label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean) and [RAM scans](../AlgorithmAnalysis/Graphs/Rules/Heap.lean).
* To browse a subject, use [`AlgorithmAnalysis.Graphs`](../AlgorithmAnalysis/Graphs.lean), [`AlgorithmAnalysis.Sequences`](../AlgorithmAnalysis/Sequences.lean), [`AlgorithmAnalysis.Structures`](../AlgorithmAnalysis/Structures.lean) or [`AlgorithmAnalysis.Dynamic`](../AlgorithmAnalysis/Dynamic.lean).
* [`AlgorithmAnalysis`](../AlgorithmAnalysis.lean) exports the whole library. To import a specific algorithm, use its file path from the [catalog](algorithms.md), replace slashes with dots and omit `.lean`. For example, `import AlgorithmAnalysis.Sequences.Ordering` gives the comparison sorts.

## Find the implementation

| Problem area | Source and contents |
| --- | --- |
| Graph structure | [Traversal](../AlgorithmAnalysis/Graphs/Traversal/) covers stack and queue search, directed and undirected components, shortest routes, orders, metrics, peeling, functional graphs and rooted trees. |
| Weighted paths | [Paths](../AlgorithmAnalysis/Graphs/Paths/) covers signed walks, matrix closure, ordered scans, target search, potentials and bottleneck thresholds. |
| Spanning forests | [Forests](../AlgorithmAnalysis/Graphs/Forests/) covers disjoint sets, Kruskal variants, threshold comparisons and Borůvka checks. |
| Flow and cut certificates | [Flow](../AlgorithmAnalysis/Graphs/Flow/) covers residual levels, shortest augmentation, candidate generators and pair cuts. |
| Matchings and covers | [Matching](../AlgorithmAnalysis/Graphs/Matching/) covers alternating paths, greedy packing, vertex covers, odd sets and assignment duality. |
| Logical constraints and tours | [Applications](../AlgorithmAnalysis/Graphs/Applications/) covers coloring, implication models, embeddings, trails, Hamiltonian search and total wrappers. [Square](../AlgorithmAnalysis/Profile/Square.lean) applies the price theory to a finite box. |
| Sequences and strings | [Sequences](../AlgorithmAnalysis/Sequences/) covers boundary search, repeated queries, sorting, selection, subsequences, maximum subarrays and pattern matching. |
| Data structures | [Structures](../AlgorithmAnalysis/Structures/) covers queues, counters, trees, interval queries with updates, heaps and coding. [Disjoint](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean) treats union and find. |
| Dynamic programming and scheduling | [Dynamic](../AlgorithmAnalysis/Dynamic/) covers binomial coefficients, suffix tables, alignments, exact change, rod cutting, matrix chains, packing, partitions and interval selection. |
| Real RAM | [Engine](../AlgorithmAnalysis/Graphs/Engine/) covers priority scans, Dijkstra, seed propagation and Stoer–Wagner. [Prim](../AlgorithmAnalysis/Graphs/Prim/) covers maximum forests, operation charges and cut certificate repair. [Nagamochi1992](../AlgorithmAnalysis/Nagamochi1992/) supplies the adapted machine, heap, linked lists and cut programs. See [NOTICE](../NOTICE). |

## Choosing a representation

* For a single measured output, use `Measured unit α`. For simultaneous counts use `Joint Event α`. For alternative outcomes and dependent continuations see [`Profile`](../AlgorithmAnalysis/Profile/Outcomes.lean).
* [`EdgeList.Edges n`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean) accepts ordered pairs of vertices in `Fin n`. `Bucket.Row n` is a function `Fin n → List (Fin n)`. `Bucket.Net n` supplies separate zero and unit rows. The [client guide](analysis.md#vertices-with-a-different-type) explains how to work with other vertex types.
* `Closure.Input n` is an optional integer matrix. `Flow.Mat n` is an integer matrix. The flow theorem requires nonnegative capacities and distinct terminals.
* `Forest.Graph n m` stores endpoints and signed weights by edge ID. Trails use their direction. Deletion and forest searches use both endpoints.
* `Matching.Graph n` is Boolean adjacency. The coloring and cover specifications describe their treatment of loops and reverse orientations.
* `Engine.Network` exposes adjacency lists of arc IDs, real seeds, weights and destinations. `SW.Graph` describes flat arrays for Dijkstra and Stoer–Wagner. `Prim.Network` carries the hypotheses for maximum spanning forests.

## Read and check the proofs

* The [reading guide](paper/README.md) pairs the AMS papers with the Lean sources and references.
* [Palomar](../Palomar/) contains the general article's independent statements, proofs, comparator and alignment. [Palomar/Applications](../Palomar/Applications/) does the same for selected application results.
* [Verification](verification.md) explains the [scripts](../scripts/), [differential tests](../scripts/tests/) and [workflows](../.github/workflows/). The [credits](CREDITS.md) identify sources and contributions.
