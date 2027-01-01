# Articles and source files

Use [Joint costs of algorithms. Scalar tests and local certificates](main.pdf) for the mathematics of comparing execution budgets. [Verifying algorithms with explicit cost models. Graphs, sequences and data structures](supporting_results.pdf) develops applications. Both are typeset with the AMS `amsart` class.

For a first experiment, run the [budget example](../../examples/Budgets.lean). The [library guide](../analysis.md) explains how to choose a cost model. The [catalog](../algorithms.md) pairs each algorithm with its source and proofs. The [complexity tables](../complexity.md) list the formulas and cost units by problem.

## Advanced algorithms

The [roadmap](../roadmap.md) links all 130 questions to Lean proofs and records each model. The papers develop selected arguments. The [main article](sections/recursive-costs.tex) includes the two-pass pairing heap potential, recursive products and path reconstruction in a corridor. The [companion](applications/advanced.tex) covers the uniform limit of median selection tails, graph algorithm counterexamples, randomized bounds and the separate pairing heap audit. The independent Palomar statements cover the results named in their two alignment files.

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

## Verifying algorithms with explicit cost models

The [source](supporting_results.tex) orders the files in [applications](applications/). Each section specifies the input representation, the result and the operations at issue. Lean names following a proof can be located in the [theorem index](../theorems.md).

* [Composition and potentials](applications/calculus.tex) supply proof rules. The [real RAM](applications/ram.tex) accounts for individual instructions.
* [Traversal](applications/exploration.tex), [paths](applications/paths.tex), [forests](applications/forest.tex), [cuts](applications/cut.tex), [augmentation](applications/augmentation.tex) and [matching](applications/matching.tex) concern graph problems.
* [Sorting and search](applications/sorting.tex), [strings](applications/patterns.tex), [data structures](applications/structures.tex), [coding](applications/coding.tex) and [table recurrences](applications/tables.tex) illustrate other cost units.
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
