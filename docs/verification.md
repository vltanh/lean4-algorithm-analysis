# Verification

## Build and run the client

Use Elan, Git and the [pinned Lean toolchain](../lean-toolchain). The manifest pins Mathlib and its dependencies. The full checks use Python 3.10 or later with PyYAML, Bash, a C++20 compiler and a Linux environment supporting the Lean comparator sandbox. The library and client alone require only the Lean project dependencies.

```bash
lake exe cache get
lake build GraphRAM
lake env lean scripts/Example.lean
```

The [example](../scripts/Example.lean) imports the [analysis module](../GraphRAM/Analysis.lean). It proves a specification for a batch of reachability queries and evaluates sample schedules with duplicate entries. See [Library use](analysis.md) for a Lake dependency.

## Check the artifact

```bash
bash scripts/test.sh
lake env lake comparator --config=Palomar/comparator.json
```

[`test.sh`](../scripts/test.sh) builds both Lake targets, runs the checks below and prints a directory for its outputs. To choose the C++ compiler set `CXX`. Build warnings about intentional `sorry` proofs belong to [`Palomar.Challenge`](../Palomar/Challenge.lean).

| Check | Evidence | Limit |
| --- | --- | --- |
| [Axiom audit](../scripts/Audit.lean) | For each declaration in the imported library and solution modules, Lean collects transitive axiom dependencies and rejects names outside `propext`, `Classical.choice` and `Quot.sound`. The [printed report](../scripts/axioms.txt) highlights selected results. | The audit excludes the challenge statements. |
| [Source alignment](../scripts/check_sync.py) | Checks the imports of the audit and [index extractor](../scripts/Index.lean), the [theorem index](theorems.md), target names, metadata, manuscript labels and local links. Executes the Lean examples in the README and guide. | The comparator checks the exported statements themselves. |
| [RAM replay](../scripts/replay.py) | [Lean exports](../scripts/Export.lean) the program trees. A Python interpreter tests instruction counts and output properties against independent calculations with integer and rational data, including arbitrary initial scratch values. See [replay.json](../scripts/replay.json). | The general real RAM guarantees come from proofs. |
| [Sparse repair](../scripts/orders.cpp) | Enumerates ordered simple graphs through seven vertices. Tests cuts at each prefix, minimizes over repairs and checks the extremal formulas. See [orders.csv](../scripts/orders.csv). | This finite search supplements the general ordered simple and parallel graph proofs. |
| [Algorithm suite](../scripts/Suite.lean) | Checks candidate acceptance separately from total wrappers. Compares signed rows, operation prices, rejected certificates, induced subsets, critical vertices, greedy outputs, constraints and flow witnesses. | The finite inputs exercise branches and cannot prove universal acceptance of a checker. |

Regenerate source links with `python3 scripts/check_sync.py --write-index` after changing declaration locations. The test compares this output to Lean's public declaration ranges.

## Comparator and preflight

[`Palomar/comparator.json`](../Palomar/comparator.json) selects the independent specifications and [`Palomar/Solution.lean`](../Palomar/Solution.lean) derives them from `GraphRAM`. The challenge imports Mathlib and contains the necessary definitions. The solution has no dependency on the challenge. The local comparator uses Lean and NanoDa. [`formalization.yaml`](../Palomar/formalization.yaml) maps each target to a manuscript label.

The RAM statements quantify over a fixed program before the input graph and memory. The library identifies the implementing programs, proves the Dijkstra parent property and gives the full invariant rules. The comparator covers the specified conclusions. Consult the [problem guide](results.md) for library results outside that selection.

The independent challenge includes the RAM instruction semantics, signed matrix interpreter and graph specifications. Its length exceeds the preferred review size in the pinned policy and remains within the hard limits.

The [manual mechanical preflight](../.github/workflows/palomar-preflight.yml) references a pinned PalomarSubmission workflow. It requires a published commit. Local checks do not establish the result of that remote job.

## Manuscript and sources

Use pdfLaTeX with Latin Modern, TikZ, microtype, titlesec, enumitem, fancyhdr, caption and the standard mathematics packages.

```bash
mkdir -p .lake/paper
cd docs/paper
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=../../.lake/paper main.tex
done
```

The [paper](paper/main.pdf) describes the graph-level Nagamochi and Ibaraki theorems from the [pinned upstream project](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da). This library includes the machine, heap and executable cut programs. The local proof of syntax-based charges on those programs is separate from the upstream correctness and time proofs. [`check-upstream.sh`](../scripts/check-upstream.sh) performs an optional networked build in a fresh directory and compares the program source beginning at its namespace. See [NOTICE](../NOTICE).

The standalone ordered repair models use vertices numbered in scan order. Their relationship to the upstream input type and the argument concerning every tie rule are mathematical discussions in the paper.
