# Graph-RAM in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-graph-ram/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-graph-ram/actions/workflows/lean.yml?query=branch%3Amain)

A Lean library for proving what a graph algorithm computes and how much work it does. Use [`GraphRAM.Analysis`](GraphRAM/Analysis.lean) to combine a postcondition with a budget, or [`GraphRAM`](GraphRAM.lean) for the algorithms and certificates.

[Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX](docs/paper/main.tex) · [Library guide](docs/analysis.md) · [Results by problem](docs/results.md) · [Theorem index](docs/theorems.md) · [Prior work](docs/prior-work.md)

## Using the library

A graph can have its own vertex type. Supply an indexing `e : V ≃ Fin n` and adjacency lists representing the edge relation. [`Analysis.Represents.query_spec`](GraphRAM/Analysis/Reachability.lean) identifies a Boolean search with reflexive transitive closure. For Mathlib's `SimpleGraph`, the postcondition is `G.Reachable x y`.

```lean
import GraphRAM.Analysis

open GraphRAM GraphRAM.Analysis

def edges : Bucket.Row 3 := fun v => if v = 0 then [1, 1] else if v = 1 then [2] else []
def answer := query (Equiv.refl _) edges 0 2

#guard answer.value
#guard answer.cost == 4
```

The duplicate entry for vertex 1 causes a second pop, even though its outgoing arcs are scanned only once. The [compiled client](scripts/Example.lean) batches queries and proves that the answers occur in input order with at most $q(1+M)$ pops for $q$ queries and $M$ stored adjacency entries. The [guide](docs/analysis.md) covers Lake setup, event prices, amortized bounds and heap clients.

## Definitions

A value of type `Measured u α` pairs an answer with a count in unit `u`. The assertion `x.Ensures b P` means `x.cost ≤ b ∧ P x.value`. For a machine program, `Within P s b Q` gives a terminating execution from memory `s` in at most `b` instructions whose final state satisfies `Q`.

For example, let $n$ count vertices and $M$ count directed arcs in a signed matrix. Bellman–Ford runs $n-1$ in-place passes and one detection pass, then searches downstream from changed vertices. At prices $r$ per relaxation attempt and $p$ per stack pop, [`Analysis.pricedSigned_spec`](GraphRAM/Analysis/Relaxation.lean) proves exact signed distances and the budget

$$
r nM + p(n+M).
$$

![A directed graph with a negative cycle between a and b, its descendant t, finite vertices s and f and an isolated vertex u.](docs/figures/signed-paths.svg)

*From $s$, the cycle through $a$ and $b$ costs $-2$ per lap. It makes the cost to $t$ unbounded below, while $f$ stays at distance four and $u$ remains unreachable. The [executable example](scripts/Example.lean) checks the labels and the cost at $r=2$ and $p=3$.*

Building adjacency lists and comparing the final rows are separate operations. [`MatrixRAM.verified`](GraphRAM/Paths/MatrixRAM.lean) gives an instruction count for a different machine that computes every row.

## Results by problem

**Direct** results concern the procedure itself. **Checked** procedures propose a result for verification. A total wrapper can use a slower reference computation if the proposal fails. [The result guide](docs/results.md) describes the assumptions, units and fallbacks for each algorithm.

| Problem | Direct results | Checked candidates |
| --- | --- | --- |
| [Reachability and distances](docs/results.md#reachability-and-distances) | Stack DFS, BFS, 0–1 BFS, transitive closure, eccentricity, center, radius, diameter, maximum reachable seed | |
| [Dependencies and connectivity](docs/results.md#dependencies-and-connectivity) | Kahn order and blocked set, DAG reduction, SCC keys, core numbers, degeneracy | DFS finish order, components, Tarjan, Kosaraju, lowlink |
| [Weighted paths](docs/results.md#weighted-paths) | Multisource Dijkstra, Bellman–Ford, signed Floyd closure, Johnson potential, DAG shortest and longest paths, widest and minimax paths | Johnson searches and DFS-based DAG rows |
| [Spanning forests and cuts](docs/results.md#spanning-forests-and-cuts) | Maximum Prim, minimum Kruskal, Stoer–Wagner, sharp sparse certificate repair | Borůvka |
| [Terminal flow and cuts](docs/results.md#terminal-flow-and-cuts) | Edmonds–Karp shortest augmentation, flow and cut duality | Layered flow, Dinic, push–relabel, Gomory–Hu pair queries |
| [Matching and covering](docs/results.md#matching-and-covering) | Greedy matching and vertex cover, odd-set inequalities, assignment duality | Hopcroft–Karp, blossom, Hungarian |
| [Coloring, logic and trails](docs/results.md#coloring-logic-and-trails) | First-fit coloring, maximal independent set, bipartiteness, implication graphs and 2-SAT | Proposed colorings, assignments and Hierholzer trails |

## Proof ideas

* A [real RAM scan](GraphRAM/Analysis/Heap.lean) separates heap operations from the rule for changing keys. The same extraction and update proof supports maximum Prim, order-reversed Dijkstra, a cut phase and propagation of real seeds.
* A [work-list ledger](GraphRAM/Traversal/Accounting.lean) counts every copy of a vertex. A full set of stack searches reaches the upper bound $n(1+M)$ exactly on edgeless or strongly connected graphs.
* A [signed row](GraphRAM/Paths/BellmanFord.lean) answers every integer threshold test. This determines the row uniquely, even when a negative closed walk affects only some destinations.
* A [sparse certificate](GraphRAM/Prim/Repair.lean) can preserve a cut value while exposing a spurious minimum side. The next layer repairs all small cuts. Matching lower bounds give the worst minimum number of restored edges, including [parallel copies](GraphRAM/Prim/Multi.lean).

## Prior work

[Sedgewick's priority-first search](https://ptgmedia.pearsoncmg.com/images/0201361213/samplechapter/sedgewickch21.pdf#page=21) separates queue work from priority choice. The [Nagamochi and Ibaraki development](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da) supplies the basis for the RAM and hollow heap. The [literature review](docs/prior-work.md) compares the algorithmic results, representations and cost models with related Lean, Isabelle, Coq and Why3 work.

## Verification

```bash
lake exe cache get
lake build GraphRAM
lake env lean scripts/Example.lean
bash scripts/test.sh
lake env lake comparator --config=Palomar/comparator.json
```

The [verification guide](docs/verification.md) lists prerequisites and scope. [Challenge](Palomar/Challenge.lean) states the selected results with intentional proof holes. [Solution](Palomar/Solution.lean) proves them from the library. The [metadata](Palomar/formalization.yaml) maps the comparator targets to the paper. The [axiom audit](scripts/Audit.lean) checks the library and solution separately from the challenge.

## Layout and credits

[Directory guide](docs/layout.md) · [Credits](docs/CREDITS.md) · [Attribution](NOTICE) · [Apache 2.0](LICENSE)

The-Anh Vu-Le maintains the project. OpenAI Codex assisted with the formalization, tests, literature review and manuscript. The credits distinguish local work from upstream sources.
