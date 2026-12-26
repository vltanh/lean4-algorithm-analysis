# Results by problem

[Analysis guide](analysis.md) · [Theorems by module](theorems.md) · [Paper](paper/main.pdf) · [Prior work](prior-work.md)

A **direct** proof applies to the output of the named algorithm. A **checker** proves a conditional claim about an accepted witness. A **total solver** either returns an accepted witness or computes an answer by another route. The tables identify both routes when a fallback exists. A blank cost claim means the proof is about the answer.

For list and matrix algorithms the namespace prefix `GraphRAM.` is implicit below. The machine namespaces `Engine`, `Prim`, `SW`, `Dijkstra` and `Charges` are global. Write $n$ for the vertex count, $M$ for the number of stored outgoing entries, and $\ell(n)$ for `Nat.log 2 n`. A symmetric list can store an undirected edge twice. A matrix has at most one weight per ordered pair.

## Reachability and distances

| Problem and representation | Result | Work or scope |
| --- | --- | --- |
| [Stack DFS, FIFO BFS and 0–1 BFS](../GraphRAM/Traversal/Bucket.lean) | `Bucket.verified` gives the exact minimum binary walk cost from a list of sources, with `none` for unreachable vertices. All-zero lists give DFS reachability, all-unit lists give BFS distances. | [`Bucket.work`](../GraphRAM/Traversal/Accounting.lean) proves $p=\lvert S\rvert+e$ removals for $e$ entries at reached vertices. Shifts $j$ satisfy $p+j\le2(\lvert S\rvert+M)$. Peak pending entries are at most $p$. |
| [Reachability on a caller's vertices](../GraphRAM/Analysis/Reachability.lean) | `Analysis.Represents.path` translates paths through an indexing. `Analysis.simpleGraph_spec` returns the truth of Mathlib reachability. | At most $1+M$ stack pops on supplied rows. Constructing rows by testing each ordered pair is separate. |
| [Reflexive transitive closure](../GraphRAM/Traversal/Rank.lean) | `Search.closure_iff` interprets the table of DFS rows. | [`Search.closure_work_eq_iff`](../GraphRAM/Traversal/Coverage.lean) gives equality in $n(1+M)$ pops precisely for edgeless or strongly connected inputs. `Bucket.allPops_eq_iff` gives the positive-outdegree criterion for binary lists. |
| [Distance, eccentricity, radius, diameter and center](../GraphRAM/Traversal/Metrics.lean) | `Search.distance_le_iff`, `diameter_finite_iff`, `radius_finite_iff` and `center_iff` characterize directed BFS metrics. | Infinite distance represents a missing walk. Finite radius needs a vertex reaching all others. Finite diameter needs mutual reachability. `diameter_le_twice_radius` assumes symmetry. |
| [Maximum seed reaching a destination](../GraphRAM/Engine/Propagation.lean) | `Propagation.verified` computes the maximum real starting value among all predecessors, including the destination. `Propagation.reachable` answers every seed threshold. | Direct. The shared real RAM scan charges $293M+251n+92n\ell(n)+24$ steps as an upper bound on represented lists. |

## Dependencies and connectivity

| Task | Guarantee and method |
| --- | --- |
| [Cycle detection and topological ordering](../GraphRAM/Traversal/Kahn.lean) | `Search.kahn_iff` gives a topological order exactly on DAGs. `kahn_blocked` identifies the remainder as all vertices downstream of directed cycles. Source selection rescans the remaining list. [`Search.cycle_iff`](../GraphRAM/Traversal/Connectivity.lean) detects cycles through a returning arc. |
| [Transitive reduction](../GraphRAM/Traversal/Reduction.lean) | `Search.reduction_path_iff` proves reachability preservation on DAGs. `reduction_minimal` forces every selected arc in every equivalent presentation. `reduction_nodup` excludes repeated output entries. |
| [Strongly connected components](../GraphRAM/Traversal/Rank.lean) | `Search.number_iff` and `number_mono` give the same key exactly on mutually reachable pairs, increasing strictly across comparable distinct components. `sorted_iff` decides when sorting by these keys gives a topological order. The DFS row budget excludes key construction. |
| [Connected components, Kosaraju and Tarjan](../GraphRAM/Traversal/Connectivity.lean) | `Search.scc_verified` certifies candidate labels up to renaming. `Total.components` on undirected edge IDs, `Total.kosaraju` and `Total.tarjan` can fall back to mutual reachability. `Total.topo` checks a DFS proposal and uses cycle detection and component order on failure. |
| [Bridges, articulation points and edge blocks](../GraphRAM/Traversal/Lowlink.lean) | `Lowlink.correct` relates deletion searches to paths. `Lowlink.solve` compares a lowlink candidate with this reference. Deleting an edge removes its own ID, preserving parallel copies. The block predicate compares surviving endpoints after each vertex deletion. Its usual block interpretation assumes loopless edges. |
| [Core decomposition and degeneracy](../GraphRAM/Traversal/Core.lean) | `Search.kCore_spec` gives the greatest induced set of minimum outdegree at least $k$. Distinct neighbors exclude the vertex itself. `coreNumber_iff` and `degeneracy_le_iff` connect membership, core numbers and a low-degree vertex in every nonempty induced set. |

## Weighted paths

| Input and algorithm | Direct guarantee | Cost or limitation |
| --- | --- | --- |
| [Dijkstra on directed arrays](../GraphRAM/Engine/Dijkstra.lean) | `Dijkstra.verified` treats nonnegative reals, an arbitrary source mask, parallel arcs and arbitrary scratch memory. Reachable nonsources have tight parent links. | At most $303M+265n+92n\ell(n)+39$ real RAM instructions, including list construction. |
| [Seeded Dijkstra](../GraphRAM/Engine/Distances.lean) and [reweighting](../GraphRAM/Engine/Extensions.lean) | `Dijkstra.seeded` allows finite starting costs on represented lists. `Dijkstra.potential` interprets a reduced-cost array satisfying $w(u,v)=h(u)+c(u,v)-h(v)$ as minimizing $h(s)+L_c$ over source walks. | The caller supplies the reweighting. The additive source term matters for unequal potentials. |
| [DAG shortest and longest paths](../GraphRAM/Paths/DAG.lean) | `Closure.Scan.one_pass_exact` handles any topological permutation. `dagShortest_exact` and `dagLongest_spec` use sorted keys under acyclicity. Weight negation yields the longest attainable cost. | [`Analysis.dag_spec`](../GraphRAM/Analysis/Relaxation.lean) counts exactly $M$ relaxations given the order. Order construction is separate. |
| [In-place Bellman–Ford](../GraphRAM/Paths/BellmanFord.lean) | `Closure.bellmanFord_exact` classifies every destination. `bellmanFord_neg_iff` gives the negative closed walk on the route. `bellmanFord_eq_floyd` proves row equality. | $nM$ attempts including the detection pass. [`Analysis.pricedSigned_exact`](../GraphRAM/Analysis/Relaxation.lean) prices the subsequent stack search separately. |
| [Johnson potential](../GraphRAM/Paths/Johnson.lean) | `Closure.potential_feasible_iff` and `exists_feasible_iff` characterize absence of negative closed walks. `potential_minimum` gives the attained minimum over all starting vertices under this hypothesis. | The ordered-set searches in Johnson's all-pairs procedure use the row checker below. |
| [Floyd closure](../GraphRAM/Paths/Closure.lean) | `Closure.verified` answers each integer threshold by existence of a walk within it. Tags distinguish unreachable, finite and unbounded below. | [`MatrixRAM.verified`](../GraphRAM/Paths/MatrixRAM.lean) charges exactly $11n^3+10n^2+9n+4$ matrix instructions from arbitrary initial registers and pages. Tagged arithmetic costs one instruction per primitive. |
| [Widest and minimax paths](../GraphRAM/Paths/Bottleneck.lean) | `Bottleneck.widest_iff` and `minimax_iff` characterize all feasible thresholds. `separating_cut` gives an upper witness for a finite widest value. | Repeated threshold searches on integer weights. The empty walk meets every threshold and is distinct from failure to reach the destination. |

[`Closure.sound`](../GraphRAM/Paths/Paths.lean) checks source value, arc inequalities and tight paths for rows without negative infinity. `Total.dag` checks a proposed DFS-based row and can use signed closure. `Total.johnson` uses closure on potential failure or rejected rows. `Total.bellmanFord` uses the direct proof.

## Spanning forests and cuts

| Task | Result | Work or scope |
| --- | --- | --- |
| [Maximum Prim](../GraphRAM/Prim/Optimal.lean) | `Prim.prim_optimal` preserves connectivity at every weight threshold, matches padded competitor weights by a dominating bijection and maximizes every monotone transformed sum. | At most $293M+250n+92n\ell(n)+24$ real RAM instructions on represented lists. Disconnected graphs and ties are allowed. `Engine.generic_prim` uses the shared scan budget. |
| [Minimum Kruskal](../GraphRAM/Forests/Forest.lean) | `Forest.minimum` compares counts above every integer threshold even with cyclic spanning lists. `Forest.optimal` minimizes every monotone transformed total among spanning forests. | Direct. Component merging uses eager relabeling. |
| [Borůvka](../GraphRAM/Forests/Boruvka.lean) | `Forest.solve` checks spanning and comparison with Kruskal's weight. | Returns the reference forest on failure. |
| [Stoer–Wagner global cut](../GraphRAM/Engine/StoerWagner.lean) | `SW.verified` returns a minimum side in original vertex names for $n\ge2$ and nonnegative real capacities. [`SW.Graph.symmetric_iff`](../GraphRAM/Engine/Extensions.lean) needs equality of total weights in both directions for each pair. | At most $3n+4+(n-1)(299M+265n+92n\ell(n)+37)$ RAM steps. `SW.time` gives a finer sum over the remaining vertices. |

### Repairing a sparse cut certificate

Keep the first $k$ backward edges of each vertex in a maximum-adjacency order. A repair restores omitted edges until every cut of size at most $k$ **in the repaired graph** contains all its original crossing edges. A spanning tree of a triangle demonstrates why the direction matters. Each leaf cut of the tree has size one although the original cut has size two.

Let $a=\min(\lambda,k+1)$ for edge connectivity $\lambda$ and $n\ge2$. The table gives the worst minimum number of restored edges over graphs and legal orders in each feasible class.

| Representation | $a\le k$ | $a=k+1$ |
| --- | --- | --- |
| [Simple graph](../GraphRAM/Prim/Repair.lean), $a<n$ | $\max(0,n-k-2)$ | $n-k-1$ |
| [Distinct parallel edge IDs](../GraphRAM/Prim/Multi.lean) | $n-2$ | $n-1$ |

`Repair.upper` and `Multi.upper` prove that the next layer suffices. `Repair.sharp` and `Multi.sharp` provide forcing examples against arbitrary repairs. The representations take the scan order as input. The paper's argument for false witnesses under every tie rule is separate from these Lean theorems.

## Terminal flow and cuts

| Task | Guarantee and method |
| --- | --- |
| [Edmonds–Karp](../GraphRAM/Flow/EdmondsKarp.lean) | `Flow.edmonds_karp` proves that `shortestFlow` returns a maximum flow and equal cut for distinct terminals and nonnegative integer capacities. `Flow.increase` proves strict progress of a potential on eligible oriented pairs. The augmentation count is at most the smaller of the optimum and `Flow.budget`. The latter is bounded by $\lvert E_*\rvert\lceil n/2\rceil$ and subtracts the initial score. This does not price BFS or matrix scans. |
| [Other flow implementations](../GraphRAM/Flow/Flow.lean) | `Flow.duality` and `Flow.verified` check skew symmetry, capacity, conservation and equality with a separating cut. The separate generators `edmondsKarp`, `dinic` and `pushRelabel` can use `Flow.maxFlow` with `shortestFlow` as fallback. |
| [Gomory–Hu pair queries](../GraphRAM/Flow/CutTree.lean) | `Flow.chain_bound` uses a chain of certified pairs for the lower bound. `Flow.certified` matches it with a separating cut for the requested pair. `Total.pairCut` can solve the pair directly. The guarantee applies per query. |

## Matching and covering

| Task | Guarantee and method |
| --- | --- |
| [Maximal matching and vertex cover](../GraphRAM/Matching/Greedy.lean) | `Matching.greedy_spec` proves that the endpoints of the matching cover every nonloop edge. Every matching has size at most twice the greedy size, and its endpoint cover has size at most twice any cover size. Adjacency may list either orientation. |
| [Maximum matching](../GraphRAM/Matching/Matching.lean) | `Matching.duality` bounds cardinality by a vertex charge plus the sum of half-cardinalities rounded down over a list of sets. Sets may overlap or repeat. `Matching.verified` proves optimality at equality. [Blossom and Hopcroft–Karp](../GraphRAM/Matching/Augment.lean) propose witnesses. `Total.matching` can enumerate edge subsets. |
| [Minimum-cost assignment](../GraphRAM/Matching/Assignment.lean) | `Assignment.verified` uses a permutation, feasible row and column potentials and equality along matched pairs. Costs may be negative. `Total.assignment` checks a Hungarian candidate and can enumerate functions to find an optimal permutation. |

## Coloring, logic and trails

| Task | Guarantee and method |
| --- | --- |
| [First-fit coloring and independent set](../GraphRAM/Applications/Coloring.lean) | `Coloring.firstFit_spec` gives different colors across edges and a zero-based color at most each vertex's degree. Either orientation counts and loops are discarded. `independent_spec` proves that the zero class is independent and dominates its complement. |
| [Bipartiteness](../GraphRAM/Traversal/Rank.lean) | `Search.proper_iff` characterizes two-colorability by separation of opposite copies in the doubled graph. `paint_proper` constructs a coloring. `Total.color` can check a proposed coloring or obstruction before using component keys. |
| [2-SAT and implications](../GraphRAM/Applications/Clauses.lean) | `Search.valuation_model` and `model_iff` treat paired implication graphs. `satisfiable_iff` gives the criterion for clauses. `encode_iff` translates a general complement map to clauses. `Total.clauses` and `Total.sat` return witnesses or proofs of impossibility. |
| [Directed Euler trail](../GraphRAM/Applications/Applications.lean) | `Search.trail` checks a Hierholzer proposal from a prescribed start against a permutation of all arc IDs. `Total.euler` can enumerate permutations to decide existence. |

The [total interfaces](../GraphRAM/Applications/Total.lean) use `Total.best_spec` for finite optimization and `Total.decideBy` for exhaustive decisions. No polynomial running time follows from these fallbacks.

## Machine and proof infrastructure

[`Nagamochi1992.runs_unique`](theorems.md) gives determinism. The [hollow heap](../GraphRAM/Nagamochi1992/External/FredmanTarjan1984/) provides the operations used by [`Engine.generic_time`](../GraphRAM/Engine/Program.lean). [`Charges.transfer` and `erase`](../GraphRAM/Prim/Charges.lean) relate the program trace to a charge per syntax node. [`Charges.client_peaks`](../GraphRAM/Engine/Extensions.lean) and `Charges.peaks` bound the cost multiplier by 6 for Prim and by 9 for Dijkstra and Stoer–Wagner. The graph proofs of the original Nagamochi and Ibaraki cut programs reside [upstream](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da).

The [comparator targets](../Palomar/Solution.lean) are a selection from these results. [Metadata](../Palomar/formalization.yaml) identifies the manuscript statement for each. [The axiom audit](../scripts/Audit.lean) covers the library and solution, including the supporting lemmas outside that selection.
