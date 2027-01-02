# Verification

[Library guide](analysis.md) · [Worked examples](../examples/) · [Articles and build instructions](paper/README.md) · [Proof index](theorems.md)

## Build and run a client

Use Elan, Git and the [pinned Lean toolchain](../lean-toolchain). The [manifest](../lake-manifest.json) pins Mathlib and its dependencies. For the library and examples, run

```bash
lake exe cache get
lake build AlgorithmAnalysis
lake env lean examples/Start.lean
lake env lean examples/Preprocessing.lean
lake env lean examples/Reachability.lean
lake env lean examples/ArrayCopy.lean
```

The files in [examples](../examples/) import the public modules directly. The independent [counting client](../scripts/Client.lean) and [graph client](../scripts/Example.lean) show how to use a proved contract inside another proof. The [dependency instructions](analysis.md#import-from-lake) apply to a separate project.

## Check the artifact

The full checks require Python 3.10 or later with PyYAML, Bash, a C++20 compiler and a Linux environment supporting the Lean comparator sandbox.

```bash
bash scripts/test.sh
lake env lake comparator --config=Palomar/comparator.json
lake env lake comparator --config=Palomar/Applications/comparator.json
```

[`test.sh`](../scripts/test.sh) calls `lake build` and prints the location of its outputs. Set `CXX` to choose a compiler and `ALGORITHM_ANALYSIS_TEST_JOBS` to control concurrency for the differential tests. Build warnings about placeholder proofs belong to the independent Challenge files.

| Check | Evidence | Limit |
| --- | --- | --- |
| [Axiom audit](../scripts/Audit.lean) | Lean collects transitive axiom dependencies for each declaration of the library and solutions and rejects names outside `propext`, `Classical.choice` and `Quot.sound`. The [report](../scripts/axioms.txt) highlights selected results. | The independent statements are excluded. |
| [Source alignment](../scripts/check_sync.py) | Checks subject exports and dependencies, declaration kinds and locations, [catalog](algorithms.md), [complexity tables](complexity.md), [index](theorems.md), target names, manuscript labels, metadata and local links. Checks each Lean code block in the Markdown documentation in isolation. | The comparator checks the exported statements themselves. |
| [Examples](../examples/) | Lean checks the printed cases using guards and checks the proofs on arbitrary inputs. | The proof determines the exact input hypotheses and charged operations. |
| [Catalogue browser tests](../site/) | Check search, navigation, pseudocode, time and space explanations and proof links in the static page. | Browser tests compare the page with the registry and entry text. The mathematical claims depend on their stated assumptions. |
| [Algorithm suite](../scripts/Suite.lean) | Compares candidate acceptance and total wrappers, including invalid certificates, signed distances, cut witnesses and price calculations. | Finite inputs exercise branches. A checked candidate may still need its fallback on another input. |
| [Differential tests](../scripts/tests/) | Cross-check outputs and costs using exhaustive small instances, independent specifications, exceptional inputs and extremal families. | These tests help detect a mismatch between the intended semantics and the formal statement. |
| [RAM replay](../scripts/replay.py) | [Lean exports](../scripts/Export.lean) the program trees. Python replays them with integer and rational data and arbitrary initial scratch values. See [replay.json](../scripts/replay.json). | The proofs establish the general real RAM guarantees. |
| [Sparse repair](../scripts/orders.cpp) | Enumerates ordered simple graphs through seven vertices. Tests cuts at each prefix, minimizes over repairs and checks the extremal formulas. See [orders.csv](../scripts/orders.csv). | This enumeration supplements the ordered simple and parallel graph proofs. |

## Maintain the catalog

Edit [`scripts/algorithms.yaml`](../scripts/algorithms.yaml) to place an algorithm under an area and a problem. Give the definition in `code`, the supporting theorem names in `proof` and the hypotheses and cost unit in `scope`. Use `checked` for a checking wrapper or `upstream` for an external graph proof.

For a runnable example, set `example` to the file name without `.lean` in [examples](../examples/). For instance, `example: Schedules` links [Schedules.lean](../examples/Schedules.lean) from each algorithm it illustrates. Link the file from the [worked example guide](../examples/README.md). The catalog check resolves the file name, checks the guide against the example directory and compiles the Lean snippets. The [test script](../scripts/test.sh) runs each example with Lean.

For measured work, give `cost.kind`, `cost.bound`, `cost.unit` and the cost theorems in `cost.proof`. Write the expression in LaTeX without dollar signs. Specify the unit, any restricted inputs and omitted work. Use `cost.highlight` and `cost.order` to include a row in the README. The optional `cost.summary` shortens the unit explanation for that table. Use `cost: correctness` for a value proof alone and `cost: checked` for a checked candidate. For a program whose theorem is upstream, the `upstream` link supplies the evidence.

For a highlighted sharp bound whose witness has a separate proof, set `cost.attainment` to its theorem name and include it in `cost.proof` after the bound. A theorem that proves both statements needs only the proof link.

In [`books.yaml`](../scripts/books.yaml), give the source, chapter or exercise title, URL and algorithm labels in `entries`. Mark a problem set with `kind: Practice`. Each algorithm label identifies a single catalog row. A source can point to entries in different areas. The generator links each specification to its readings and exercises. The [chapter index](roadmap.md#textbooks) leads to the Lean definitions. The [exercise index](roadmap.md#exercises) groups the applicable examples, specifications and cost formulas.

For a [course question](roadmap.md#questions), set `target` to its numeric ID in any problem group. Edit the question, reading and status in the Markdown table. The renderer groups rows by problem, inserts the model from `scope` and resolves every proof link from the Lean index. Related entries may share a question within the same problem. A proved row covers the stated model, including any oracle assumptions.

For a numerical performance guarantee, `quality` records approximation bounds, `probability` records events, `regret` records cumulative loss against a comparator and `limit` records limiting values. Use the unit field to state whether a bound is expected, conditional or worst case.

The [renderer](../scripts/catalog.py) takes source locations from the [Lean index extractor](../scripts/Index.lean). Run

```bash
lake build
python3 scripts/check_sync.py --write-index
python3 scripts/check_sync.py
```

The output includes the [overview](../README.md#complexity-results), [nested list](../README.md#algorithms-by-problem), detailed catalog, complexity tables, theorem index and imports in the audit and extractor. The checker resolves the definition and proof links from Lean and checks the generated text. The formulas and growth summaries are editorial descriptions of the linked results. Review them against the theorem statements when changing a cost model. Keep examples in the README and library guide self-contained so that a reader can run a single snippet.

## Comparator and preflight

Each package states the selected mathematical claims using Mathlib and definitions in its Challenge file. The corresponding Solution imports the library independently. The comparator checks the named statements with Lean and NanoDa. Each alignment pairs the Lean declaration with a label in the article.

| Scope | Specification and proof | Configuration | Alignment |
| --- | --- | --- | --- |
| [Joint costs](paper/main.pdf) | [Challenge](../Palomar/Challenge.lean) and [Solution](../Palomar/Solution.lean) | [Comparator](../Palomar/comparator.json) | [Metadata](../Palomar/formalization.yaml) |
| [Applications](paper/supporting_results.pdf) | [Challenge](../Palomar/Applications/Challenge.lean) and [Solution](../Palomar/Applications/Solution.lean) | [Comparator](../Palomar/Applications/comparator.json) | [Metadata](../Palomar/Applications/formalization.yaml) |

The machine statements quantify over a fixed program before the graph and memory. The [results guide](results.md) gives the program names, stronger library results and the scope of conditional checkers. The application Challenge includes the instruction semantics, matrix interpreter and graph definitions. Its length exceeds the preferred review size in the [pinned policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/248e2df9927bb3af9d2c7f6fa92f31b62dbd559f/CONTRIBUTING.md) and remains within the hard limits.

The [manual preflight](../.github/workflows/palomar-preflight.yml) invokes a pinned PalomarSubmission workflow for the selected package. It requires a commit on GitHub. A local comparator run does not invoke that workflow.

## Upstream programs

The [companion](paper/supporting_results.pdf) distinguishes the graph-level Nagamochi and Ibaraki results in the [pinned Lean project](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da) from the local machine, heap and executable programs. [`check-upstream.sh`](../scripts/check-upstream.sh) accepts a clean checkout at that revision or a fresh destination. It checks the linked theorem locations and compares the [heap instructions](../AlgorithmAnalysis/RAM/HollowHeap/Program.lean) and [cut programs](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean) in the order of the upstream source. It builds the separate proofs and runs their audit and dependency checks. The local RAM library builds independently. See [NOTICE](../NOTICE).

The [repair theorems](results.md#repairing-a-sparse-cut-certificate) use vertices numbered in scan order. The [tie argument](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Ties.lean) holds for every order satisfying the stated maximum-adjacency condition. Applying it to a concrete machine run requires identifying that run's vertices, order and retained ranks.
