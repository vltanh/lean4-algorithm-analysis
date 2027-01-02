# Articles and source files

Use [Joint costs of algorithms. Scalar tests and local certificates](main.pdf) for the mathematics of comparing execution budgets. [Verifying algorithms with explicit cost models. Graphs, sequences and data structures](supporting_results.pdf) develops applications. Both are typeset with the AMS `amsart` class.

For a first experiment, run the [budget example](../../examples/Budgets.lean). The [library guide](../analysis.md) explains how to choose a cost model. The [catalog](../algorithms.md) pairs each algorithm with its source and proofs. The [complexity tables](../complexity.md) list the formulas and cost units by problem.

The [textbook guide](../roadmap.md) pairs course questions with their hypotheses and Lean proofs. The independent Palomar statements cover the results named in their alignment files.

## Joint costs of algorithms

Start with [the read and write example](sections/introduction.tex). It shows why checking every linear price can still accept an infeasible resource plan.

| Question | Article source | Lean entry point |
| --- | --- | --- |
| Which outcomes may be discarded before a continuation? | [Observation and composition](sections/observations.tex) | [Outcomes](../../AlgorithmAnalysis/Profile/Outcomes.lean) |
| Which scalar tests suffice? | [Exposure](sections/exposure.tex) and [classes of prices](sections/classes.tex) | [Probes](../../AlgorithmAnalysis/Profile/Tests/Probes.lean) and [linear prices](../../AlgorithmAnalysis/Profile/Tests/Linear.lean) |
| How large must the prices be? | [Least prices](sections/tariffs.tex), [integer ranges](sections/range.tex) and [rigidity](sections/saturation.tex) | [Minimum](../../AlgorithmAnalysis/Profile/Prices/Minimum.lean), [range](../../AlgorithmAnalysis/Profile/Prices/Range.lean) and [rigidity](../../AlgorithmAnalysis/Profile/Prices/Rigidity.lean) |
| How do price and test limits interact? | [A square box](sections/square.tex) | [Example](../../AlgorithmAnalysis/Profile/Optimization/Square.lean) and [optimizer](../../AlgorithmAnalysis/Profile/Optimization/Optimize.lean) |
| How can a finite table certify every successful run? | [Local certificates](sections/certificates.tex) and [finite horizons](sections/iteration.tex) | [Certificates](../../AlgorithmAnalysis/Profile/Systems/Certificates.lean) and [queries](../../AlgorithmAnalysis/Profile/Systems/Queries.lean) |
| What work is charged? | [Implementation](sections/implementation.tex) | [Block representation](../../AlgorithmAnalysis/Profile/Prices/Blocks.lean) and [search](../../AlgorithmAnalysis/Profile/Optimization/SearchBound.lean) |

[Root source](main.tex) · [References](references.tex) · [Palomar alignment](../../Palomar/formalization.yaml) · [Independent statements](../../Palomar/Challenge.lean) · [Proofs](../../Palomar/Solution.lean)

The [recursive cost arguments](sections/recursive-costs.tex) include [Karatsuba multiplication](../../AlgorithmAnalysis/Advanced/Karatsuba.lean), [median selection](../../AlgorithmAnalysis/Advanced/Five.lean), [optimal search trees](../../AlgorithmAnalysis/Advanced/Knuth.lean), [subsequence reconstruction](../../AlgorithmAnalysis/Advanced/Hirschberg.lean), [k-d trees](../../AlgorithmAnalysis/Advanced/KDTree.lean), [incremental optimization](../../AlgorithmAnalysis/Advanced/Incremental.lean) and [pairing heaps](../../AlgorithmAnalysis/Advanced/Pairing.lean). The [audit](../../scripts/Audit.lean) maps the article's named results to their Lean declarations and records which proofs use them.

## Verifying algorithms with explicit cost models

The [source](supporting_results.tex) orders the files in [applications](applications/). Each section specifies the input representation, the result and the operations at issue. Lean names following a proof can be located in the [theorem index](../theorems.md).

* [Composition and potentials](applications/calculus.tex) supply proof rules. The [real RAM](applications/ram.tex) accounts for individual instructions.
* Graph problems
  * Start with [traversal](applications/exploration.tex), [DFS forests](applications/routes.tex), [components and separators](applications/separation.tex), [successors](applications/functions.tex) and [topological order](applications/peel.tex).
  * Compare [Dijkstra](applications/paths.tex), [Floyd–Warshall](applications/matrix.tex), [Bellman–Ford](applications/passes.tex), [goal-directed search](applications/targets.tex) and [path counts and schedules](applications/objectives.tex).
  * For spanning forests, see [Prim](applications/prim.tex), [Kruskal and disjoint sets](applications/forest.tex) and [Borůvka](applications/spanning.tex). For cuts, see [Stoer–Wagner](applications/cut.tex), [sparse certificates](applications/sparse.tex) and [repair](applications/repair.tex).
  * [Augmentation](applications/augmentation.tex), [level graphs and preflows](applications/networks.tex) and [flow witnesses](applications/flow.tex) lead to [matching and assignment](applications/matching.tex). See [tours](applications/trails.tex), [rounding](applications/rounding.tex) and [checked solvers](applications/total.tex) for other search problems.
* [Sorting and search](applications/sorting.tex) and [selection](applications/selection.tex) count probes, comparisons and partition work.
* [Subsequences and string matching](applications/patterns.tex), [parsing and automata](applications/languages.tex) and [coding](applications/coding.tex) study sequences.
* [Linear structures and ranges](applications/structures.tex), [dictionaries](applications/dictionaries.tex), [indexes](applications/indexes.tex), [hashing](applications/hashing.tex) and [priority queues](applications/priority.tex) compare query and update costs.
* [Dynamic programming and scheduling](applications/tables.tex) construct optimal witnesses. [Covering, clustering and linear optimization](applications/optimization.tex) analyze bounds on solutions and search steps.
* [Arithmetic and transforms](applications/arithmetic.tex), [geometry](applications/geometry.tex) and [streaming and online decisions](applications/streaming.tex) cover products, distance queries, sampling and regret.
* [Contest algorithms](applications/contest.tex) covers two-seat packing, peak attendance, greedy capacity search, Fenwick selection, lazy affine updates, rectangle sums, Euclidean witnesses, signed affine floor sums, segmented sieving, Boolean transforms and the criterion for Walsh injectivity, Li Chao trees, rerooting, matching, subset sums, enumeration, Mo ordering, distinct counts, digit DP on integer intervals, binomial and multinomial tables, impartial games, planar geometry, rank-based substring queries, the exact comparison maximum for Manacher’s algorithm, bounded knapsack, grid searches and discounted paths. The [worked examples](../../examples/Contest.lean) exercise these operations.
* [Related work](applications/literature.tex), [checks](applications/checks.tex) and [references](applications/references.tex) describe earlier results, external dependencies and verification.

[Palomar alignment](../../Palomar/Applications/formalization.yaml) · [Independent statements](../../Palomar/Applications/Challenge.lean) · [Proofs](../../Palomar/Applications/Solution.lean)

## Compile the PDFs

Use pdfLaTeX with `amsart`, Latin Modern, AMS symbols, `array`, `booktabs`, `microtype`, TikZ, `enumitem`, `geometry` and `hyperref`. The bibliographies are TeX inputs. Run from the repository root.

```bash
set -e
mkdir -p .lake/paper
cd docs/paper
export SOURCE_DATE_EPOCH=1798243200 TZ=UTC
for paper in main supporting_results; do
  for pass in 1 2 3; do
    pdflatex -halt-on-error -file-line-error -interaction=nonstopmode \
      -output-directory=../../.lake/paper "$paper.tex"
  done
done
```

Look in `.lake/paper` at the repository root for the PDFs and log files. The [CI workflow](../../.github/workflows/lean.yml) checks unresolved references and overflowing boxes. The [verification guide](../verification.md) explains how to check the statement labels, Lean proofs and programs.
