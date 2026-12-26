# Directory guide

[`GraphRAM.lean`](../GraphRAM.lean) imports the algorithm library. [`GraphRAM/Analysis.lean`](../GraphRAM/Analysis.lean) is the entry point for building clients. The [problem guide](results.md) describes guarantees and the [theorem index](theorems.md) links to individual declarations.

| Directory | Contents |
| --- | --- |
| [Analysis](../GraphRAM/Analysis/) | Typed event costs, composition, amortized folds, first visits, queue accounting, relation and simple graph adapters, relaxation counts and the real RAM invariant rule |
| [Traversal](../GraphRAM/Traversal/) | Binary lengths, closure rows, SCC keys, source removal, transitive reduction, graph metrics, cores and lowlink checks |
| [Paths](../GraphRAM/Paths/) | Signed walks, matrix closure, Bellman–Ford, DAG passes, Johnson potentials, row checkers and bottleneck thresholds |
| [Forests](../GraphRAM/Forests/) | Minimum forests on integer-weight edge IDs, threshold comparisons and Borůvka checks |
| [Flow](../GraphRAM/Flow/) | Residual levels, shortest augmentations, flow certificates, candidate generators and pair cuts |
| [Matching](../GraphRAM/Matching/) | Greedy packing, vertex covers, odd-set bounds, augmenting algorithms and assignment duality |
| [Applications](../GraphRAM/Applications/) | Coloring, independent sets, implication graphs, clauses, Euler trails and total wrappers |
| [Engine](../GraphRAM/Engine/) | Real RAM scan, arc lists, reweighting, Dijkstra, seed propagation, contractions and Stoer–Wagner |
| [Prim](../GraphRAM/Prim/) | Maximum forests, priority budgets, operation charges and cut certificate repair |
| [Nagamochi1992](../GraphRAM/Nagamochi1992/) | Adapted machine, heap, linked lists and executable cut programs. See [NOTICE](../NOTICE). |
| [Palomar](../Palomar/) | Independent statements, proofs, comparator configuration and manuscript alignment |
| [scripts](../scripts/) | Client example, theorem extraction, axiom audit, differential tests, replay interpreter and finite enumeration |
| [docs/paper](paper/) | [Manuscript](paper/main.pdf) and [LaTeX source](paper/main.tex) |
| [Workflows](../.github/workflows/) | Lean checks, manuscript build and manual mechanical preflight |

## Choosing a representation

* `Bucket.Row n` is a function `Fin n → List (Fin n)`. `Bucket.Net n` supplies separate zero and unit rows. See [the client guide](analysis.md) to transport a relation on another vertex type.
* `Closure.Input n` is an optional integer matrix. `Flow.Mat n` is an integer matrix. The flow theorem requires nonnegative capacities and distinct terminals.
* `Forest.Graph n m` stores endpoints and signed weights by edge ID. Whether an edge is directed depends on the consumer. A trail uses its direction, while deletion and forest searches use both endpoints.
* `Matching.Graph n` is Boolean adjacency. The coloring and cover specifications describe their treatment of loops and reverse orientations.
* `Engine.Network` exposes adjacency lists of arc IDs, real seeds, weights and destinations. `SW.Graph` describes flat arrays for Dijkstra and Stoer–Wagner. `Prim.Network` carries the hypotheses for maximum spanning forests.

See [Verification](verification.md) for the build commands and [Credits](CREDITS.md) for provenance.
