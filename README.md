# Graph-RAM in Lean 4

[Paper](paper/graph_ram.pdf) · [LaTeX source](paper/graph_ram.tex) · [Lean entry point](GraphRAM.lean) · [Axiom report](scripts/axioms.txt) · [Reproduction](#reproduce-the-checks)

Which graph algorithms share the same running-time proof? Which answers can
a caller verify without trusting the algorithm that proposed them? This project
studies both questions. The proofs distinguish RAM instructions, traversal
events, augmentations and correctness of checked results.

## Six families of graph algorithms

**Direct** means the theorem concerns the algorithm's execution or its returned
value. **Checked** means a theorem certifies accepted answers. A total interface
can run a second computation when a check fails. See §18 of the paper for each
fallback and §20 for reproducibility.

| Family | Direct proofs | Additional checked implementations |
| --- | --- | --- |
| 1. Traversal | [BFS, stack DFS and 0–1 BFS](GraphRAM/Bucket.lean), [exact work](GraphRAM/Accounting.lean), [reachability and cycles](GraphRAM/Connectivity.lean), [transitive closure, topological sorting and bipartiteness](GraphRAM/Rank.lean) | DFS finishing order, connected-component labels and parity coloring |
| 2. Components and separators | [Component keys](GraphRAM/Rank.lean) agree exactly on mutually reachable pairs. [Deletion tests](GraphRAM/Lowlink.lean) characterize bridges, articulation points and edge blocks | [Tarjan and Kosaraju](GraphRAM/Connectivity.lean), low-link search with parent edge IDs |
| 3. Shortest paths | [Dijkstra](Engine/Dijkstra.lean), [signed Floyd–Warshall](GraphRAM/Closure.lean) and [matrix time](GraphRAM/MatrixRAM.lean) | [DAG relaxation, Bellman–Ford and Johnson](GraphRAM/Paths.lean) |
| 4. Spanning forests | [Maximum Prim](Prim/Optimal.lean), [minimum Kruskal](GraphRAM/Forest.lean) and [monotone objectives](GraphRAM/Boruvka.lean) | Borůvka, with a Kruskal cost comparison |
| 5. Flows, cuts and bipartite matching | [Edmonds–Karp](GraphRAM/EdmondsKarp.lean) with [BFS levels](GraphRAM/Levels.lean) and [augmentation](GraphRAM/Route.lean), [Stoer–Wagner](Engine/StoerWagner.lean) | [Dinic and push–relabel](GraphRAM/Flow.lean), [Gomory–Hu queries](GraphRAM/CutTree.lean), [Hopcroft–Karp](GraphRAM/Augment.lean) |
| 6. Matching and applications | [Clause-level 2-SAT](GraphRAM/Clauses.lean), [matching upper bounds](GraphRAM/Matching.lean) and [assignment duality](GraphRAM/Assignment.lean) | [Edmonds blossom](GraphRAM/Augment.lean), Hungarian assignment, [Hierholzer trails and implication-graph 2-SAT](GraphRAM/Applications.lean) |

### Main results beyond the heap scan

* **Traversal.** Starting with a list of sources, including repetitions, the
  work list removes exactly the number of sources plus the total outdegree
  of reachable vertices. This includes stale copies, loops and parallel arcs.
  Summed over all sources, [Search.closure_work](GraphRAM/Rank.lean) gives
  exactly $n+\sum_s e_s$ removals and at most $n(1+M)$, where $e_s$ counts
  adjacency entries reachable from $s$.
* **Component order.** A rank constructed from predecessor sets is monotone
  along paths and separates different SCCs. It gives constructive decisions for
  topological sorting, coloring and 2-SAT without enumerating assignments or
  vertex orders. Computing the rank uses the whole reachability relation.
* **Signed closure.** Each ordered pair has an exact finite minimum, no walk,
  or walks of arbitrarily negative cost. The two-page tagged-integer machine
  takes exactly $11n^3+10n^2+9n+4$ steps from arbitrary scratch contents.
  It uses four cost registers and two working pages of $n^2$ cells each.
* **Kruskal.** At every threshold the result has at most as many heavier edges
  as any spanning list, including cyclic lists. It minimizes the sum of every
  nondecreasing integer transformation of the weights among spanning forests.
* **Edmonds–Karp.** On a nonnegative integral capacity matrix with distinct
  terminals, `Flow.shortestFlow` returns both a maximum flow and a minimum cut.
  The augmentation count is bounded by the smaller of the optimum and the
  remaining potential in §15. This is an augmentation bound. The program
  scans matrix rows to find predecessors.
* **Matching.** Any list of vertex subsets can supplement a vertex cover.
  Each set contributes half its size rounded down to the upper bound.
  Overlapping and repeated sets are allowed. Equality certifies optimality.

### Using the proofs

```lean
import GraphRAM
open GraphRAM

#check Bucket.work
#check Search.number_iff
#check Search.satisfiable_iff
#check MatrixRAM.verified
#check Forest.minimum
#check Flow.edmonds_karp
#check Matching.verified

-- The two unit clauses x and ¬x contradict each other.
def contradiction2 : Search.Formula 1 := [(0, 0), (1, 1)]
#eval match Total.clauses contradiction2 with
  | .yes _ _ => true
  | .no _ => false
```

[Total.lean](GraphRAM/Total.lean) exposes decisions or certified solutions.
The signed path interfaces can call verified closure. `Flow.maxFlow` and
`Total.pairCut` can invoke the direct flow solver. The Gomory–Hu proof
certifies individual queries. A guarantee for the whole tree from the
constructor alone remains open. Edge blocks use the surviving-endpoint
deletion criterion on loopless multigraphs.

On a rejected certificate, the total matching, assignment and Euler interfaces
can enumerate edge subsets, maps and arc permutations respectively. Use
`Matching.solve`, `Assignment.solve` or `Search.trail` to obtain an optional
checked answer without that expense. A checker proof alone gives no bound
on a candidate generator's running time or guarantee that it always passes.

## A shared real RAM program

One scan maintains a concrete multi-root hollow heap. The three clients
differ in the offer made by a scanned arc from `x` to `y`.

| Client | Offer | What the result certifies |
| --- | --- | --- |
| [Maximum Prim](Engine/Relax.lean) | `w` | The forest preserves connected components at every weight threshold |
| [Multisource Dijkstra](Engine/Dijkstra.lean) | `r[x] + w`, with reversed queue order | Shortest distances, reachability and acyclic tight parent links |
| [Stoer–Wagner](Engine/StoerWagner.lean) | `r[y] + w` in each phase | A global minimum cut value and a side in the original vertex names |

### Verified step bounds for heap programs

Let $n$ count vertices, $M$ count stored arcs including parallel copies, and
$L(n)=\lfloor\log_2 n\rfloor$ for positive $n$, with $L(0)=0$.

| Lean theorem | Input | Upper bound in RAM steps |
| --- | --- | --- |
| [Engine.generic_time](Engine/Program.lean) | Linked lists and initial keys | $293M+251n+92nL(n)+24$ |
| [Dijkstra.verified](Engine/Dijkstra.lean) | Flat arc arrays and source mask | $303M+265n+92nL(n)+39$ |
| [SW.verified](Engine/StoerWagner.lean) | Flat arc arrays, $n\ge 2$ | $3n+4+\sum_{k=2}^n(299M+255k+10n+92kL(k)+37)$ |

For the usual two arcs per undirected edge, Stoer–Wagner takes
$O(nm+n^2\log n)$ steps for $m$ edges. The proof includes constructing lists
at every phase, saving a witness, contracting the last pair and renumbering.
The Dijkstra bound also includes list construction. Both programs accept
arbitrary initial scratch contents.

**Scope of the generic theorem.** [Rule and Trace](Engine/Model.lean) describe
the update language and the order of the actual extractions and list updates.
A rule may add the current keys, the arc weight, zero and one in any combination.
Every strict improvement updates the key and parent. The time proof needs
no sign or symmetry hypothesis. Each client separately proves what the trace
means. [Dual.run](Engine/Dual.lean) reverses the order for the additive
sublanguage without the real literal one, preserving the exact step count.

**Inputs and outputs.** The two complete programs read `n`, `M` and zero-based
arrays `U`, `V`, `wt` of valid arc endpoints and nonnegative real weights.
They allow ties, loops, parallel entries, zero weights and disconnected graphs.

* **Dijkstra** takes every vertex with `start[v] = 1` as a source, including
  the case of no sources. It computes a finite marker `D` for unreachable
  vertices. Elsewhere `r[v]` is the shortest distance. Follow `par[v]` from
  reachable nonsources to recover a shortest path.
  [Dijkstra.seeded](Engine/Distances.lean) allows arbitrary finite starting
  costs, even negative ones. [Dijkstra.potential](Engine/Extensions.lean)
  applies to signed original lengths given nonnegative reduced lengths.
  Finding a feasible potential is outside this bound.
* **Stoer–Wagner** requires equal total capacities in opposite directions
  for each vertex pair. A single arc of weight five may face reverse arcs
  of weights two and three. [SW.Graph.symmetric_iff](Engine/Extensions.lean)
  proves this criterion sufficient and necessary for symmetry of all set flows.
  The entries with `side[v] = 1` form a nonempty proper side of capacity `opt`.

**Cost model.** The main bounds count assignments, skips and guard evaluations.
[Charges.transfer](Prim/Charges.lean) and [the client bounds](Engine/Extensions.lean)
also charge for the operations inside expressions. With these charges both
complete programs use at most nine times their displayed bounds. For a generic
rule the factor depends on its syntax. The model uses exact addition and
comparison. Bit costs, floating-point errors and native wall time lie outside it.

## Spanning forests and sparse cut certificates

The specialized [Prim.prim_optimal](Prim/Optimal.lean) saves one step per
vertex over the generic budget. Given a strict lower sentinel, it handles
signed weights, isolated vertices and ties. Its sorted weight list dominates
every competing forest's list, padding roots with the sentinel. This yields
optimality for every nondecreasing weight transformation among spanning forests.

**Exact repair cost.** Number vertices in a
  maximum-adjacency order and retain the first k scan forests. Add original
  edges until every cut of size at most k in the result has exactly the same
  crossing edges in the original graph. For n ≥ 2 the following table gives the
  worst minimum number of additions over all graphs and allowed orders in each
  class. The next forest always suffices.

| Input | Each fixed connectivity λ ≤ k | All λ > k grouped together |
| --- | ---: | ---: |
| Simple graph | max(0, n − k − 2) | n − k − 1 |
| Multigraph | n − 2 | n − 1 |

Only feasible classes are considered. The right column is attained at λ = k + 1.
The problem asks for all small cuts to be trustworthy. A solver seeking just one
witness can use other information. The additional every-order example in §9.1
is a paper proof.

## Reproduce the checks

Use Elan with the pinned Lean 4.26.0 toolchain, Git, Bash, Python 3.12 and a C++20
compiler. The Python checks use only the standard library. The first command
downloads the dependencies and their compiled cache. Mathlib is pinned by the
manifest.

```sh
lake exe cache get
bash scripts/test.sh
```

For Lean alone use `lake build` followed by `lake env lean scripts/Audit.lean`.
The full script builds the library, checks the axiom output against
[scripts/axioms.txt](scripts/axioms.txt), exports the eight actual program trees
and compares the Python and C++ results to saved reference outputs. It also runs
[the graph suite](scripts/Suite.lean). To repeat just that suite after building,
run `lake env bash scripts/suite.sh`.

The suite checks all 1,100 simple graphs through five vertices and all 531
directed graphs with loops through three vertices. It tests 1,024 two-variable
clause sets, 256 implication patterns, 64 general complement cases, 150 weighted
inputs, 100 directed flow networks and 1,400 ordered queries on 100 symmetric
networks. It checks candidate outputs directly, including whether the
certificates pass. Separate examples deliberately corrupt answers and exercise
recovery.

The imported heap and the new proofs have no admitted obligations. The audit of 80 declarations
reports only the usual Lean axioms or a subset of them.

| Entry point | Contents |
| --- | --- |
| [GraphRAM.lean](GraphRAM.lean) | Imports the complete local development |
| [Engine/Program.lean](Engine/Program.lean) and [Engine/Scan.lean](Engine/Scan.lean) | Generic program, heap accounting and sequential update semantics |
| [Engine/Sources.lean](Engine/Sources.lean) and [Engine/Dijkstra.lean](Engine/Dijkstra.lean) | Reachability, finite marker, parents and full shortest-path program |
| [Engine/Phase.lean](Engine/Phase.lean) and [Engine/Contract.lean](Engine/Contract.lean) | Last-pair lemma, projected cuts and preservation of the best witness |
| [Engine/Load.lean](Engine/Load.lean) and [Engine/Update.lean](Engine/Update.lean) | List construction, witness storage and contraction loops |
| [Prim/Program.lean](Prim/Program.lean) and [Prim/Scan.lean](Prim/Scan.lean) | Machine code, representation, loop invariants and explicit budgets |
| [Prim/Certificate.lean](Prim/Certificate.lean) and [Prim/Optimal.lean](Prim/Optimal.lean) | `Prim.prim_optimal`, threshold paths and monotone objectives |
| [Prim/Charges.lean](Prim/Charges.lean) | `Charges.transfer`, `Charges.erase`, `Charges.peaks`, `Charges.prim_fine` |
| [Prim/Repair.lean](Prim/Repair.lean) and [Prim/Multi.lean](Prim/Multi.lean) | `Repair.sharp` and `Multi.sharp` with arbitrary k and capped connectivity |
| [Nagamochi1992](Nagamochi1992) | Extracted machine, program trees and multi-root hollow heap |
| [scripts/replay.py](scripts/replay.py) | Independent interpreter and exhaustive cut oracle, with [reference counts](scripts/replay.json) |
| [scripts/orders.cpp](scripts/orders.cpp) | All ordered simple graphs through seven vertices, with [reference counts](scripts/orders.csv) |

The interpreter checks 4,877 multisource runs and 4,877 finite-seed runs
against Floyd–Warshall, and 1,348 Stoer–Wagner runs against all nontrivial
cuts. It also checks 1,098 generic Prim runs, 1,500 specialized Prim runs,
1,498 inputs for each of the two Nagamochi–Ibaraki solvers and 3,361
threshold runs. The ordered graph check optimizes 502,178 repairs
and verifies the maxima in all 104 feasible parameter classes for 2 ≤ n ≤ 7
and 0 ≤ k < n. It tests 31,013,966 cuts across thresholds. For positive k
it finds a minimum hitting set for the omitted edges of false cuts. At zero
it uses the number of connected components. These finite checks supplement
the general proofs.

## Upstream Nagamochi–Ibaraki proofs

The local build includes the heap, generic scan, Prim, Dijkstra, Stoer–Wagner
and all 21 modules in [GraphRAM](GraphRAM).
The [original Nagamochi–Ibaraki development](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da)
contains the proofs for three additional programs in §8. It uses a separate Lean
4.37.0-rc1 project. The [pinned CI run](https://github.com/formal-network-science/lean4-nagamochi1992/actions/runs/51411450377)
passed. The full upstream proof build was not repeated locally. Those three
programs in this repository are the same program texts after module syntax
changes. The numerical surcharge factors are proved here on those programs.
The two scan-order models are standalone. The translation from the upstream
graph definitions is explained mathematically in §20.

To fetch and independently check the full upstream development, run the
following optional command with network access, Elan and a fresh checkout path.
It also compares the executable program source against this repository.

```sh
bash scripts/check-upstream.sh upstream-check
```

## Manuscript

Use pdfLaTeX twice with a full TeX Live installation.

```sh
cd paper
pdflatex -halt-on-error graph_ram.tex
pdflatex -halt-on-error graph_ram.tex
```

See [NOTICE](NOTICE) for attribution and the scope of the port. The paper
is a research draft. The literature comparison makes no priority claim.
