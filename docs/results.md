# Results by problem

[Algorithms by problem](algorithms.md) · [Complexity tables](complexity.md) · [Analysis guide](analysis.md) · [Theorems by module](theorems.md) · [AMS paper](paper/main.pdf) · [Applications](paper/supporting_results.pdf) · [Prior work](prior-work.md)

* [Advanced algorithms](roadmap.md) links all six phases to their hypotheses and Lean statements. See the [subject index](algorithms.md#advanced-algorithms) for definitions and the [performance tables](complexity.md#advanced-algorithms) for costs and quality guarantees.
* [General theory](#joint-costs-and-scalar-tests) covers execution budgets, prices, [finite systems](#certifying-successful-executions) and [rules for proving costs](#proving-a-cost-bound).
* [Graph algorithms](#reachability-and-distances) cover [dependencies and connectivity](#dependencies-and-connectivity), [weighted paths](#weighted-paths), [spanning forests and cuts](#spanning-forests-and-cuts), [flow](#terminal-flow-and-cuts), [matching](#matching-and-covering) and [logic and trails](#coloring-logic-and-trails).
* [Sequences](#search-sorting-and-selection), [segments and strings](#strings-and-subsequences), [data structures](#data-structures-and-coding) and [optimization](#dynamic-programming-and-constraint-solving) illustrate comparisons, storage access, table cells and search tests.

A **direct** proof applies to the output of the named algorithm. A **checker** proves a conditional claim about an accepted witness. A **total solver** either returns an accepted witness or computes an answer by another route. The tables identify both routes when a fallback exists. For each implementation, consult the [cost table](complexity.md) for the unit and the stages included.

## Joint costs and scalar tests

The [budget example](../examples/Budgets.lean) asks whether one read and one write fit either a read-only plan or a write-only plan. [`Profile.Covered A B`](../AlgorithmAnalysis/Profile/Basic.lean) requires every vector in $A$ to fit **one** vector in $B$ in every coordinate. The plans may depend on the execution. Comparing independent maxima would miss this distinction.

* [Pareto pruning](../AlgorithmAnalysis/Profile/Basic.lean) retains the unique antichain of maximal elements with the same lower closure. It is contained in every finite set with that lower closure.
* [Result-dependent sequencing](../AlgorithmAnalysis/Profile/Outcomes.lean) adds costs along each possible continuation. Pruning separately by result at either stage preserves the summary. Coverage at each result is equivalent to passing the capped observations after every continuation.
* [Scalar tests](../AlgorithmAnalysis/Profile/Tests/Probes.lean) compare the maxima of the same monotone price, shifted by one to distinguish the empty set from a zero price. A target is exposed if its price exceeds that of every point that fails to cover it. Tests are adequate exactly when they expose every target. Each price exposes a chain. The least number of unrestricted tests on a finite order equals its [width](../AlgorithmAnalysis/Profile/Tests/Chains.lean).

The [cost of computing a profile](../AlgorithmAnalysis/Profile/Work.lean) is separate from the costs encoded in it. For example, an exhaustive frontier scan compares every ordered pair of $r$ distinct candidates, for $r^2$ dominance tests. In a sequence, $r$ counts distinct outcomes after combining compatible stages and before pruning. A dominance test may itself compare several coordinates.

Let $B=\prod_i\{0,\dots,b_i\}$, $D=\sum_i b_i$, $V=\prod_i(1+b_i)$ and $W$ be the size of rank $\lfloor D/2\rfloor$. Rank is the sum of the coordinates. [Symmetric chains](../AlgorithmAnalysis/Profile/Tests/Box.lean) give width $W$. Diminishing returns means that the marginal cost of a fixed increment cannot increase when its starting vector increases.

| Prices on the box | Exact requirement |
| --- | --- |
| [Nonnegative linear](../AlgorithmAnalysis/Profile/Tests/Linear.lean) | For Boolean axes, $W$ tests suffice and are necessary. If exactly one axis has cap at least two, the minimum is $2^d$ for $d$ unit axes. With more such long axes even the family of all linear prices fails. |
| [One unit-price cap per axis](../AlgorithmAnalysis/Profile/Tests/Single.lean) | A cap vector $t$ prices $x$ by $\sum_i\min(x_i,t_i)$. After clipping $t$ to the box, the unique minimal set of targets contains all points with at least two positive entries and the upper endpoint of each positive axis. For the zero box use the origin. |
| [Integer prices with diminishing returns](../AlgorithmAnalysis/Profile/Prices/Compile.lean) | $W$ tests suffice. Each is a sum of coordinate functions. The [least normalized price](../AlgorithmAnalysis/Profile/Prices/Minimum.lean) for any prescribed chain is pointwise minimal even among prices that couple the counters. |
| [A price exposing a point at every rank](../AlgorithmAnalysis/Profile/Prices/Saturation.lean) | Under diminishing returns $f(b)-f(0)\ge V-1$. [Equality](../AlgorithmAnalysis/Profile/Prices/Positional.lean) forces mixed-radix positional weights up to an additive constant and a permutation of the axes. |

### Test count and price ceiling

The [block compiler](../AlgorithmAnalysis/Profile/Prices/Blocks.lean) processes a chain backwards, starting with $q=0$. For a step $p\le t$, starting the chain at zero, it stores the rate $c_i=1+\sum_{j\ne i}q_j$ and sets $q_i'=q_i+(t_i-p_i)c_i$. A block contributes $\sum_i c_i\max(0,\min(x_i,t_i)-p_i)$ at $x$. For $h$ steps and $a$ axes, compilation writes $ah$ entries and evaluation reads $ah$. Using the full chain decomposition gives $aV$ entries in each case. Schedule generation, maxima, the sums of the $q_i$ and bit complexity are separate.

For chain $C$ let $P_C$ be its least price with $P_C(0)=0$. If $\Delta_j$ are the rank increments, then

$$
1+P_C(b)\le\prod_j(1+\Delta_j)\le 2^D.
$$

The [first inequality](../AlgorithmAnalysis/Profile/Prices/Digits.lean) is tight exactly when each coordinate increases at most once. A test budget $k$ and ceiling $r$ are [feasible together](../AlgorithmAnalysis/Profile/Prices/Capacity.lean) exactly when $B$ partitions into at most $k$ chains with $P_C(b)\le r$ on each. Necessarily $k\ge W$ and $r\ge D$. The [range theorem](../AlgorithmAnalysis/Profile/Prices/Range.lean) gives sufficiency at $k=W$ and $r=2^D-1$. For $B=\{0,1,2\}^2$ the [minimal pairs](../AlgorithmAnalysis/Profile/Optimization/Square.lean) are $(5,4),(4,5),(3,6)$. Symmetric chain partitions require ceiling at least eight.

[Exact search](../AlgorithmAnalysis/Profile/Optimization/SearchBound.lean) processes points in descending rank and treats unused labels symmetrically. It charges each label tried and each leaf test. At depth $i$ there are at most $\sum_{j=0}^k S(i,j)$ distinct prefixes, where $S$ denotes Stirling numbers of the second kind. The bound is the smaller of the full labelled search budget and $1+k\sum_{i<V}\sum_{j=0}^k S(i,j)$. The [optimizer](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean) minimizes either budget given the other, with failure precisely for an impossible fixed budget.

## Certifying successful executions

[`Profile.System`](../AlgorithmAnalysis/Profile/Systems/Certificates.lean) observes finite executions ending at designated exits. A row is exact when it is an antichain of attainable costs covering every successful cost from its state. Local closure under stopping and extending proves the upper bound. A decreasing rank on the entries certifies attainment by repeated extension from a successor or a zero-cost stop. Together these conditions characterize exactness. With $n$ states ranks below $n$ suffice.

Let $F_j(s)$ contain the maximal costs of successful runs with fewer than $j$ transitions. [Iteration](../AlgorithmAnalysis/Profile/Systems/Iteration.lean) yields every bounded row when $F_n=F_{n+1}$ globally. From a specified start, compare the rows at **every reachable state** on the coordinates of interest. [Projected coverage](../AlgorithmAnalysis/Profile/Systems/Local.lean) of $F_{n+1}$ by $F_n$ is equivalent to boundedness on those coordinates. An unbounded coordinate admits a [reachable closed segment](../AlgorithmAnalysis/Profile/Systems/Pumping.lean) with positive cost in that coordinate and an exit path.

The [queries](../AlgorithmAnalysis/Profile/Systems/Queries.lean) distinguish an unattainable exit, a finite peak and an unbounded coordinate. For $e$ exits and $M$ listed transitions the horizons cost exactly $\sum_{j=0}^{n}(e+\sum_{(s,a,t)}\#F_j(t))$ candidates before pruning. A box containing the shorter runs gives an upper bound $(n+1)e+nMW$. Backward propagation charges $\max(0,n-1)M$ transition inspections separately.

## Proving a cost bound

[`Measured.Ensures`](../AlgorithmAnalysis/Core/Cost.lean) states a result property and a bound in one unit. [`Measured.cheaper`](../AlgorithmAnalysis/Core/Choice.lean) executes the branch with the smaller proved budget when both have the same postcondition. [`Joint`](../AlgorithmAnalysis/Core/Joint.lean) composes several charges on the same execution. For finitely many counters [`Bounds.all_prices`](../AlgorithmAnalysis/Core/Complexity.lean) identifies componentwise big-O bounds with bounds for every fixed nonnegative integer price vector. [Simulation](../AlgorithmAnalysis/Core/Ledger.lean) transfers local potential balances to exact or bounded trace costs, including the residual credit. The [guide](analysis.md) works through the proof obligations.

## Reachability and distances

The prefix `AlgorithmAnalysis.` is implicit in the library names below. Write $n$ for the vertex count, $M$ for the number of stored outgoing entries, and $\ell(n)$ for `Nat.log 2 n`. A symmetric list can store an undirected edge twice. A matrix has at most one weight per ordered pair.

| Problem and representation | Result | Work or scope |
| --- | --- | --- |
| [Stack DFS, FIFO BFS and 0–1 BFS](../AlgorithmAnalysis/Graphs/Traversal/Bucket.lean) | `Bucket.verified` gives the exact minimum binary walk cost from a list of sources, with `none` for unreachable vertices. All-zero lists give DFS reachability, all-unit lists give BFS distances. | [`Bucket.work`](../AlgorithmAnalysis/Graphs/Traversal/Accounting.lean) proves $p=\lvert S\rvert+e$ removals for $e$ entries at reached vertices. With $j$ level changes, [`Bounds.traverse_reached`](../AlgorithmAnalysis/Graphs/Traversal/Cost.lean) gives $p+j\le\lvert S\rvert+2e\le\lvert S\rvert+2M$. Peak pending entries are at most $p$. |
| [Batch queries on an edge list](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean) | `EdgeList.batch_spec` gives reflexive directed reachability in query order, allowing loops and repeated arcs. | A list of $m$ arcs costs $m$ insertions at construction. The $q$ queries cost at most $q(1+m)$ pops in all. |
| [Shortest route and membership](../AlgorithmAnalysis/Graphs/Traversal/Routes.lean) | `Routes.shortest_spec` returns a simple shortest route or reports failure. Sorted rows give the lexicographically least shortest route. `through_iff` tests membership in some shortest route. | Reconstruction uses at most $1+2D$ reverse search events for $D$ distinct arcs and at most $M$ forward inspections. Membership uses at most $2+2(M+D)$ queue events across both searches. These bounds exclude transposition. |
| [Reachability on a caller's vertices](../AlgorithmAnalysis/Graphs/Rules/Reachability.lean) | `Bounds.Represents.path` translates paths through an indexing. `Bounds.simpleGraph_spec` returns the truth of Mathlib reachability. | At most $1+M$ stack pops on supplied rows. Constructing rows by testing each ordered pair is separate. |
| [Reflexive transitive closure](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean) | `Search.closure_iff` interprets the table of DFS rows. | [`Search.closure_work_eq_iff`](../AlgorithmAnalysis/Graphs/Traversal/Coverage.lean) gives equality in $n(1+M)$ pops precisely for edgeless or strongly connected inputs. `Bucket.allPops_eq_iff` gives the positive-outdegree criterion for binary lists. |
| [Distance, eccentricity, radius, diameter and center](../AlgorithmAnalysis/Graphs/Traversal/Metrics.lean) | `Search.distance_le_iff`, `diameter_finite_iff`, `radius_finite_iff` and `center_iff` characterize directed BFS metrics. | `Search.metrics_spec` bounds the shared searches by $n(1+2M)$ queue events. Infinite distance represents a missing walk. Finite radius needs a vertex reaching all others. Finite diameter needs mutual reachability. `diameter_le_twice_radius` assumes symmetry. |
| [Maximum seed reaching a destination](../AlgorithmAnalysis/Graphs/Paths/Propagation.lean) | `Propagation.verified` computes the maximum real starting value among all predecessors, including the destination. `Propagation.reachable` answers every seed threshold. | Direct. The shared real RAM scan charges $293M+251n+92n\ell(n)+24$ steps as an upper bound on represented lists. |

## Dependencies and connectivity

| Task | Guarantee and method |
| --- | --- |
| [Cycle detection and topological ordering](../AlgorithmAnalysis/Graphs/Traversal/Kahn.lean) | `Search.kahn_iff` gives a topological order exactly on DAGs. `kahn_blocked` identifies the remainder as all vertices downstream of directed cycles. [Source selection](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean) makes at most $n(n+1)/2$ source tests. Arcs from each larger index to every smaller one [attain the bound](../examples/Elimination.lean). [`Search.cycle_iff`](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean) detects cycles through a returning arc. The search uses at most $M(1+M)$ stack pops. |
| [Transitive reduction](../AlgorithmAnalysis/Graphs/Traversal/Reduction.lean) | `Search.reduction_path_iff` proves reachability preservation on DAGs. `reduction_minimal` forces every selected arc in every equivalent presentation. `reduction_nodup` excludes repeated output entries. |
| [Strongly connected components](../AlgorithmAnalysis/Graphs/Traversal/Rank.lean) | `Search.number_iff` and `number_mono` give the same key exactly on mutually reachable pairs, increasing strictly across comparable distinct components. `sorted_iff` decides when sorting by these keys gives a topological order. The DFS row budget excludes key construction. |
| [DFS forest, reverse finish order and Kosaraju](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean) | A full forest uses $2n+M$ stack requests. Root tags give components on symmetric inputs. Reverse finish order is topological exactly on DAGs. Kosaraju labels exactly the strong components in $4n+M+D$ requests with $D$ distinct directed arcs. Building the transpose is separate. |
| [Checked components, Kosaraju and Tarjan](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean) | `Search.scc_verified` certifies candidate labels up to renaming. `Total.components` on undirected edge IDs, `Total.kosaraju` and `Total.tarjan` can fall back to mutual reachability. `Total.topo` checks a DFS proposal and uses cycle detection and component order on failure. |
| [Bridges, articulation points and edge blocks](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean) | `Lowlink.correct` relates deletion searches to paths. `Lowlink.solve` compares a lowlink candidate with this reference. `Lowlink.byDeletion_exact` counts $m+n^2+n^3$ reachability queries with shared tables. Deleting an edge removes its own ID, preserving parallel copies. The block predicate compares surviving endpoints after each vertex deletion. Its usual block interpretation assumes loopless edges. |
| [Core decomposition and degeneracy](../AlgorithmAnalysis/Graphs/Traversal/Peeling.lean) | `Search.kCore_spec` gives the greatest induced set of minimum outdegree at least $k$. Distinct neighbors exclude the vertex itself. `coreNumber_iff` and `degeneracy_le_iff` connect membership, core numbers and a low-degree vertex in every nonempty induced set. [Repeated passes](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean) cost at most $n(n+1)/2$ degree tests per threshold. A table shares the thresholds $0,\ldots,n$ across all vertices. |
| [Floyd cycle finding](../AlgorithmAnalysis/Graphs/Traversal/Cycle.lean) | For stem length $\mu$, period $\lambda$ and least positive multiple $k$ of $\lambda$ with $k\ge\mu$, the cost is exactly $3k+2\mu+\lambda$ successor calls. The sharp maximum is $\max(4n,5n-4)$. |
| [Binary lifting](../AlgorithmAnalysis/Graphs/Traversal/Lifting.lean) | Build $nh$ table cells and use $h$ bit tests for a jump modulo $2^h$. Under the depth invariant and the level bound, a lowest common ancestor query uses $2h$ tests when alignment suffices and $3h+1$ otherwise. |

## Weighted paths

| Input and algorithm | Direct guarantee | Cost or limitation |
| --- | --- | --- |
| [Label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean) and [A*](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean) | Order-preserving, nondecreasing edge actions suffice. A consistent integer heuristic gives exact goal distances. A zero heuristic gives Dijkstra on nonnegative integer lengths. | Linear selection and relaxations cost $\binom{n}{2}+M$ for a full run. Stopping at the target saves at least its outdegree. |
| [Dijkstra on directed arrays](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean) | `Dijkstra.verified` treats nonnegative reals, an arbitrary source mask, parallel arcs and arbitrary scratch memory. Reachable nonsources have tight parent links. | At most $303M+265n+92n\ell(n)+39$ real RAM instructions, including list construction. |
| [Seeded Dijkstra](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Distances.lean) and [reweighting](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Potential.lean) | `Dijkstra.seeded` allows finite starting costs on represented lists. `Dijkstra.potential` interprets a reduced-cost array satisfying $w(u,v)=h(u)+c(u,v)-h(v)$ as minimizing $h(s)+L_c$ over source walks. | The caller supplies the reweighting. The additive source term matters for unequal potentials. |
| [DAG shortest and longest paths](../AlgorithmAnalysis/Graphs/Paths/DAG.lean) | `Closure.Scan.one_pass_exact` handles any topological permutation. `dagShortest_exact` and `dagLongest_spec` use sorted keys under acyclicity. Weight negation yields the longest attainable cost. | [`Bounds.dag_spec` and `Bounds.longestPass_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean) count exactly $M$ relaxations for either objective given the order. Order construction is separate. |
| [In-place Bellman–Ford](../AlgorithmAnalysis/Graphs/Paths/BellmanFord.lean) | `Closure.bellmanFord_exact` classifies every destination. `bellmanFord_neg_iff` gives the negative closed walk on the route. `bellmanFord_eq_floyd` proves row equality. | $nM$ attempts including the detection pass. [`Bounds.pricedSigned_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean) prices the subsequent stack search separately. |
| [Johnson potential](../AlgorithmAnalysis/Graphs/Paths/Johnson.lean) | `Closure.potential_feasible_iff` and `exists_feasible_iff` characterize absence of negative closed walks. `potential_minimum` gives the attained minimum over all starting vertices under this hypothesis. | `AllPairs.prepare_exact` gives $\max(0,n-1)M$ relaxations before checking feasibility. |
| [Johnson all pairs](../AlgorithmAnalysis/Graphs/Paths/AllPairs.lean) | `AllPairs.johnson_spec` returns all distances or rejects exactly in the presence of a negative cycle. | $\max(0,n-1)M$ relaxation attempts for the potential, $M$ feasibility visits and $n(\binom{n}{2}+M)$ search events on success, zero search events on failure. |
| [Floyd closure](../AlgorithmAnalysis/Graphs/Paths/Closure.lean) | `Closure.verified` answers each integer threshold by existence of a walk within it. Tags distinguish unreachable, finite and unbounded below. | `Closure.measuredFloyd_exact` counts $n^3$ pivot cell updates. [`MatrixRAM.verified`](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean) charges exactly $11n^3+10n^2+9n+4$ matrix instructions from arbitrary initial registers and pages. Tagged arithmetic costs one instruction per primitive. |
| [Widest and minimax paths](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean) | `Bottleneck.widest_iff` and `minimax_iff` characterize all feasible thresholds. `separating_cut` gives an upper witness for a finite widest value. | The [threshold searches](../AlgorithmAnalysis/Graphs/Paths/Bottleneck.lean) use at most $M(1+M)$ stack pops per objective. The empty walk meets every threshold and is distinct from failure to reach the destination. |

[`Closure.sound`](../AlgorithmAnalysis/Graphs/Paths/Certificates.lean) checks source value, arc inequalities and tight paths for rows without negative infinity. [`Bounds.checkRow_spec`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean) bounds the tight-arc search by $1+M$ pops. `Total.dag` checks a proposed DFS-based row and can use signed closure. `Total.johnson` uses closure on potential failure or rejected rows. `Total.bellmanFord` uses the direct proof.

## Spanning forests and cuts

| Task | Result | Work or scope |
| --- | --- | --- |
| [Maximum Prim](../AlgorithmAnalysis/Graphs/Forests/Prim/Optimal.lean) | `Prim.prim_optimal` preserves connectivity at every weight threshold, matches padded competitor weights by a dominating bijection and maximizes every monotone transformed sum. | At most $293M+250n+92n\ell(n)+24$ real RAM instructions on represented lists. Disconnected graphs and ties are allowed. `Engine.generic_prim` uses the shared scan budget. |
| [Minimum Kruskal](../AlgorithmAnalysis/Graphs/Forests/Kruskal.lean) | `Forest.minimum` compares counts above every integer threshold even with cyclic spanning lists. `Forest.optimal` minimizes every monotone transformed total among spanning forests. | `Forest.measuredKruskal_exact` counts $m$ edge decisions and $nk$ label entries written for $k$ accepted edges. Sorting is separate. |
| [Kruskal with mergesort and union by size](../AlgorithmAnalysis/Graphs/Forests/SortedKruskal.lean) | Ties are broken by edge ID. The selected list agrees exactly with the eager scan. | For $m$ edges and $d=\lceil\log_2(\max(1,m))\rceil$, at most $md+1-2^d$ comparisons and $2m(1+\ell(n))$ parent reads. |
| [Borůvka](../AlgorithmAnalysis/Graphs/Forests/Boruvka.lean) | `Forest.solve` checks spanning and comparison with Kruskal's weight. | Returns the reference forest on failure. |
| [Stoer–Wagner global cut](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean) | `SW.verified` returns a minimum side in original vertex names for $n\ge2$ and nonnegative real capacities. [`FlatArcs.Graph.symmetric_iff`](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Capacities.lean) needs equality of total weights in both directions for each pair. | At most $3n+4+(n-1)(299M+265n+92n\ell(n)+37)$ RAM steps. `SW.time` gives a finer sum over the remaining vertices. |

### Repairing a sparse cut certificate

Keep the first $k$ backward edges of each vertex in a maximum-adjacency order. A repair restores omitted edges until every cut of size at most $k$ **in the repaired graph** contains all its original crossing edges. A spanning tree of a triangle demonstrates why the direction matters. Each leaf cut of the tree has size one although the original cut has size two.

Let $a=\min(\lambda,k+1)$ for edge connectivity $\lambda$ and $n\ge2$. The table gives the worst minimum number of restored edges over graphs and legal orders in each feasible class.

| Representation | $a\le k$ | $a=k+1$ |
| --- | --- | --- |
| [Simple graph](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Repair.lean), $a<n$ | $\max(0,n-k-2)$ | $n-k-1$ |
| [Distinct parallel edge IDs](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Multigraph.lean) | $n-2$ | $n-1$ |

`Repair.upper` and `Multi.upper` prove that the next layer suffices. `Repair.sharp` and `Multi.sharp` provide forcing examples against arbitrary repairs. The representations take the scan order as input. For a clique of size $s\ge k+2$, $r\ge2$ independent vertices joined to the whole clique and an extra vertex adjacent to exactly $k\ge1$ clique vertices, [`Repair.Split.forced`](../AlgorithmAnalysis/Graphs/Cuts/Certificates/Ties.lean) forces at least $r-1$ restorations under **every** maximum-adjacency order. `scarce_sharp` exhibits an order with exactly $r-1$ exposed independent vertices.

## Terminal flow and cuts

| Task | Guarantee and method |
| --- | --- |
| [Edmonds–Karp](../AlgorithmAnalysis/Graphs/Flow/EdmondsKarp.lean) | `Flow.edmonds_karp` proves that `shortestFlow` returns a maximum flow and equal cut for distinct terminals and nonnegative integer capacities. `Flow.increase` proves strict progress of a potential on eligible oriented pairs. The augmentation count is at most the smaller of the optimum and `Flow.budget`. The latter is bounded by $\lvert E_*\rvert\lceil n/2\rceil$ and subtracts the initial score. This does not price BFS or matrix scans. |
| [Other flow implementations](../AlgorithmAnalysis/Graphs/Flow/Residual.lean) | `Flow.duality` and `Flow.verified` check skew symmetry, capacity, conservation and equality with a separating cut. The separate generators `edmondsKarp`, `dinic` and `pushRelabel` can use `Flow.maxFlow` with `shortestFlow` as fallback. |
| [Gomory–Hu pair queries](../AlgorithmAnalysis/Graphs/Flow/CutTree.lean) | `Flow.chain_bound` uses a chain of certified pairs for the lower bound. `Flow.certified` matches it with a separating cut for the requested pair. `Total.pairCut` can solve the pair directly. The guarantee applies per query. |

## Matching and covering

| Task | Guarantee and method |
| --- | --- |
| [Maximal matching and vertex cover](../AlgorithmAnalysis/Graphs/Matching/Greedy.lean) | `Matching.greedy_spec` proves that the endpoints of the matching cover every nonloop edge. Every matching has size at most twice the greedy size, and its endpoint cover has size at most twice any cover size. Adjacency may list either orientation. `Matching.measuredGreedy_exact` counts $n^2$ ordered pair decisions for the matching and cover together. |
| [Bipartite matching, minimum cover and Hall witnesses](../AlgorithmAnalysis/Graphs/Matching/Bipartite.lean) | The integral flow yields a matching and cover of equal size $q$ in exactly $q$ successful augmentations. For $n$ left vertices, the cut gives a set of maximum deficiency $n-q$. This produces an injection or a witness to its impossibility. |
| [Maximum matching](../AlgorithmAnalysis/Graphs/Matching/Certificates.lean) | `Matching.duality` bounds cardinality by a vertex charge plus the sum of half-cardinalities rounded down over a list of sets. Sets may overlap or repeat. `Matching.verified` proves optimality at equality. [Blossom and Hopcroft–Karp](../AlgorithmAnalysis/Graphs/Matching/Augment.lean) propose witnesses. `Total.matching` can enumerate edge subsets. |
| [Minimum-cost assignment](../AlgorithmAnalysis/Graphs/Matching/Assignment.lean) | `Assignment.verified` uses a permutation, feasible row and column potentials and equality along matched pairs. Costs may be negative. `Total.assignment` checks a Hungarian candidate and can enumerate functions to find an optimal permutation. |

## Coloring, logic and trails

| Task | Guarantee and method |
| --- | --- |
| [First-fit coloring and independent set](../AlgorithmAnalysis/Graphs/Constraints/Coloring.lean) | `Coloring.firstFit_spec` gives different colors across edges and a zero-based color at most each vertex's degree. Either orientation counts and loops are discarded. `independent_spec` proves that the zero class is independent and dominates its complement. Both results share $n^2$ neighbor tests. This excludes choosing free colors. |
| [Bipartiteness](../AlgorithmAnalysis/Graphs/Constraints/Models.lean) | `Search.proper_iff` characterizes two-colorability by separation of opposite copies in the doubled graph. `paint_proper` constructs a coloring. `Total.color` can check a proposed coloring or obstruction before using component keys. |
| [2-SAT and implications](../AlgorithmAnalysis/Graphs/Constraints/Clauses.lean) | `Search.valuation_model` and `model_iff` treat paired implication graphs. `satisfiable_iff` gives the criterion for clauses. `encode_iff` translates a general complement map to clauses. `Total.clauses` and `Total.sat` return witnesses or proofs of impossibility. |
| [Component-ranked implication solving](../AlgorithmAnalysis/Graphs/Constraints/Implications.lean) | `Postorder.sat_spec` gives a decision by DFS and transpose search. `extendModel_nearest` characterizes the least change to a satisfying model after requiring additional literals. |
| [Hierholzer splicing](../AlgorithmAnalysis/Graphs/Tours/Euler.lean) | `Tours.euler_iff` characterizes prescribed endpoints by the degree equations and reachability of every tail from the start. `solve_spec` gives a trail or a proof of infeasibility. Success costs $2m+1$ requests for an outgoing arc, excluding list search and validation. |
| [Checked Euler trail](../AlgorithmAnalysis/Graphs/Tours/Check.lean) | `Search.trail` checks a Hierholzer proposal from a prescribed start against a permutation of all arc IDs. `Total.euler` can enumerate permutations to decide existence. |

The [total interfaces](../AlgorithmAnalysis/Graphs/Checked.lean) use `Total.best_spec` for finite optimization and `Total.decideBy` for exhaustive decisions. No polynomial running time follows from these fallbacks.

## Search, sorting and selection

For list length $n$ set $L(n)=\lceil\log_2 n\rceil$ when $n>0$, $L(0)=0$, $P(n)=n(n-1)/2$, and $T(n)=nL(n)+1-2^{L(n)}$. These counts use comparisons or probes. They leave out allocation, copying, list traversal and arithmetic unless specified.

| Task | Guarantee and cost |
| --- | --- |
| [Boundary search](../AlgorithmAnalysis/Core/Threshold.lean) and [equal ranges](../AlgorithmAnalysis/Sequences/Boundary.lean) | A linear scan stops at the first true position. For a monotone test on $n$ positions, binary search has optimal deterministic worst cost $L(n+1)$. Exponential search from zero uses at most $2L(a+1)+1$ probes for answer $a$. A sorted vector needs at most $2L(n+1)$ probes for both ends of a key's range. |
| [Frequency queries](../AlgorithmAnalysis/Sequences/Frequency.lean) | A scan per key uses exactly $qn$ comparisons. Sorting once and looking up each key costs at most $T(n)+2qL(n+1)$. The adaptive procedure meets the smaller budget. The [example](../examples/Preprocessing.lean) proves a strict advantage on a batch size without assumptions about the data order. |
| [Comparison sorting](../AlgorithmAnalysis/Sequences/Ordering.lean) | All return the ordered permutation, including ties. With $I$ strict inversions, insertion costs between $I$ and $\min(P(n),I+\max(0,n-1))$. Selection and bubble sorts cost exactly $P(n)$. Mergesort uses at most $T(n)$. First-pivot quicksort uses at most $P(n)$, attained on sorted inputs. |
| [Stable radix sort](../AlgorithmAnalysis/Sequences/Radix.lean) | For base $r>0$, $i$ passes order records stably by the remainder modulo $r^i$, with exactly $i(n+r)$ insertions and bucket visits. For keys below $r^i$ the output agrees with stable mergesort. |
| [Quickselect, median and extrema](../AlgorithmAnalysis/Sequences/Selection.lean) | The selected key straddles the requested zero-based rank in the strict and weak counts, or the procedure fails for $k\ge n$. The cost on sorted input is $P(n)-P(\max(0,n-1-k))$. A paired scan computes both extremes in $\lfloor 3\max(0,n-1)/2\rfloor$ comparisons. |

## Strings and subsequences

For contiguous segments [`MaxSegment.kadane`](../AlgorithmAnalysis/Sequences/MaxSegment.lean) returns the largest sum allowing the empty segment in exactly $2n$ comparisons. `nonempty` requires an entry, returns `none` for an empty list and uses $2\max(0,n-1)$ comparisons. Where a nonempty optimum exists, the first answer is its maximum with zero.

Repeated subarray queries can use an [interval index](../AlgorithmAnalysis/DataStructures/RangeIndex.lean). At height $h=L(n)$, the [maximum subarray implementation](../AlgorithmAnalysis/Sequences/MaxSegment.lean) pays $n+4(2^h-1)$ key comparisons to build and $1+4h$ per in-range replacement. A half-open interval query uses at most $4\max(0,2h-1)$ comparisons and agrees with the empty-allowed scan on the clipped sublist. See the [price of each operation](../examples/README.md#query-a-changing-sequence).

* [Knuth–Morris–Pratt](../AlgorithmAnalysis/Sequences/Pattern.lean) reports precisely the occurrences, including overlaps. For pattern length $m$ and text length $n$ the sharp maximum number of symbol comparisons for preprocessing and scanning together is zero at $m=0$, $n$ at $m=1$ and $2m-3+\max(0,2n-1)$ otherwise. [`Pattern.kmp_worst_attained`](../AlgorithmAnalysis/Sequences/Pattern.lean) constructs inputs attaining the bound on a ternary alphabet.
* [Longest increasing subsequence](../AlgorithmAnalysis/Sequences/Subsequence.lean) computes the optimum length $k$ by keeping minimum tails. For $B(k)=\sum_{j=1}^k L(j)$ the probe count lies between $B(k)+n-k$ and $B(k)+(n-k)L(k+1)$. Both bounds are attained at each feasible pair of lengths.
* [Suffix tables](../AlgorithmAnalysis/DynamicProgramming/Grid.lean) charge exactly $mn$ interior cells on lengths $m,n$. The longest common subsequence and shortest common supersequence have witness lengths $u,v$ with $u+v=m+n$. Unit edit distance $d$ is a metric satisfying $\max(m,n)\le d+u$ and $d+2u\le m+n$. Equality $d+m=n$ characterizes the first sequence being a subsequence of the second.

## Data structures and coding

| Structure | Guarantee and cost |
| --- | --- |
| [Queue and binary counter](../AlgorithmAnalysis/DataStructures/Queue.lean) | From empty, $n$ queue requests cost at most $\max(0,2n-1)$ requests and transfers. For $n>1$ equality requires exactly $n-1$ pushes and a final pop. Incrementing from zero $n$ times flips $2n-\operatorname{popcount}(n)$ bits. |
| [Binary search tree](../AlgorithmAnalysis/DataStructures/SearchTree.lean) | Search, insertion and deletion use at most the initial height in node visits. A deepest key attains that lookup cost. Median rebuilding preserves the inorder list, constructs $n$ nodes and attains minimum height $L(n+1)$. |
| [Segment tree](../AlgorithmAnalysis/DataStructures/SegmentTree.lean) | Ordered products on $2^h$ leaves need $2^h-1$ joins to build. An in-range point replacement uses $h$. Worst query costs are $h$ for prefixes and suffixes and $\max(0,2h-1)$ for intervals. Commutativity is unnecessary. |
| [Leftist heap](../AlgorithmAnalysis/DataStructures/Leftist.lean) | Melding heaps of ranks $a,b$ uses at most $\max(0,a+b-1)$ comparisons. Rank is at most $\lfloor\log_2(n+1)\rfloor$. Both bounds are sharp. Successive insertions and extractions sort in at most $3n\lfloor\log_2(n+1)\rfloor$ comparisons. |
| [Disjoint sets](../AlgorithmAnalysis/Graphs/Forests/Disjoint.lean) | Union by size bounds a root search by $1+\ell(n)$ reads. Path compression preserves the partition and charges the same reads as finding the root. An immediate lookup on the compressed path uses at most two reads. |
| [Huffman coding](../AlgorithmAnalysis/Sequences/Coding/Huffman.lean) and [two queues](../AlgorithmAnalysis/Sequences/Coding/TwoQueue.lean) | The prefix code minimizes weighted length and its decoder recognizes exactly the root-to-leaf words. Decoding $b$ bits uses at most $b$ branch decisions, with equality on success. Repeated minima cost $\max(0,n-1)^2$ comparisons. For sorted weights the queue algorithm has sharp maximum $\max(0,2n-5)$ front comparisons. Sorting first adds at most $T(n)$. |

## Dynamic programming and constraint solving

* [Pascal’s triangle](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean) computes $\binom{n}{k}$ for $0\le k\le n$ with $n\min(k,n-k)$ additions by filling a row prefix or $k(n-k)$ additions by filling the dependency rectangle. The [worked proof](../examples/Layers.lean) shows why the saving is strict in the interior.
* [Exact fill](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean) minimizes the sum of signed prices over reusable pieces of positive width. It returns a witness or certifies infeasibility. A stock list of length $m$ and target $n$ incur $nm$ trials, including zero-width, oversized and duplicate entries. Unit prices give **minimum coin change**. Negating selling prices gives **maximum revenue rod cutting** with no waste.
* [Matrix-chain order](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean) finds a parenthesization of $n$ consecutive matrices minimizing the number of scalar multiplications. The planner tries exactly $(n^3-n)/6$ splits. It returns no plan precisely when $n=0$. [Examples](../examples/Planning.lean) distinguish the trial count from the optimum.
* [Knapsack and partition](../AlgorithmAnalysis/DynamicProgramming/Packing.lean) return optimal sublists. The 0/1 table charges exactly $n(c+1)$ cells at capacity $c$, including zero-weight items. Equal weights and profits decide subset sum. An odd total precludes equal partition immediately. A half-total capacity gives an optimal division between identical processors for both maximum load and load difference.
* [Interval scheduling](../AlgorithmAnalysis/DynamicProgramming/Scheduling.lean) gives a maximum-cardinality sublist in finish order with $n$ compatibility tests. In start order the maximum-reward recurrence has sharp worst cost $n+B(n)$ comparisons. Positive durations extend the optima to arbitrary feasible arrangements.
* [Permutation search](../AlgorithmAnalysis/Core/Permute.lean) with $j$ remaining items has trial budget $H(0)=1$, $H(j+1)=(j+1)(1+H(j))$, with $j!\le H(j)\le4j!-2$. The [Hamiltonian solver](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean) uses a fixed start and returns a path or cycle visiting each vertex exactly once, or proves infeasibility. Circuit failure can attain $H(n-1)$.
* [Finite-domain search](../AlgorithmAnalysis/Core/Constraints.lean) tries each domain in order. With terminal budget one, a domain of size $d$ before a suffix of budget $b$ gives $d(1+b)$ tests. Any partial test must preserve restrictions of acceptable total maps. [Applications](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean) include exact coloring, cliques, independent sets, vertex covers, graph embeddings and nonattacking queens.

## Machine and proof infrastructure

[`RAM.runs_unique`](../AlgorithmAnalysis/RAM/Logic.lean) gives determinism. The [hollow heap](../AlgorithmAnalysis/RAM/HollowHeap/) supplies the queue operations used by [`Engine.generic_time`](../AlgorithmAnalysis/Graphs/PriorityScan/Program.lean). [`Charges.transfer` and `erase`](../AlgorithmAnalysis/RAM/Charges.lean) relate the instruction trace to a charge per executed event. The [array copy example](../examples/ArrayCopy.lean) uses these rules without a graph.

[`Charges.rule_peaks`](../AlgorithmAnalysis/Graphs/PriorityScan/Charges.lean) bounds charges for the scan rules. The multiplier for [Prim](../AlgorithmAnalysis/Graphs/Forests/Prim/Charges.lean) is 6. For [Dijkstra](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean) and [Stoer–Wagner](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean) it is 9. [`Charges.cut_peaks`](../AlgorithmAnalysis/Graphs/Cuts/Costs.lean) gives the factors for the [Nagamochi–Ibaraki programs](../AlgorithmAnalysis/Graphs/Cuts/NagamochiIbaraki.lean), whose graph proofs reside [upstream](https://github.com/formal-network-science/lean4-nagamochi1992/tree/8b0d817a1ef2a510cde1fa489c44a80cf36e13da).

The [joint-cost alignment](../Palomar/formalization.yaml) and [application alignment](../Palomar/Applications/formalization.yaml) pair selected conclusions with manuscript labels. The [axiom audit](../scripts/Audit.lean) covers the library and solutions, including the supporting lemmas outside that selection.
