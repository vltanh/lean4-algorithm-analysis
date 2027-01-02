# Graph algorithms

[Problem catalog](../../docs/algorithms.md#graph-algorithms) · [Complexity tables](../../docs/complexity.md#graph-algorithms) · [Edge-list example](../../examples/Reachability.lean)

Choose a problem, then a representation. For example, `import AlgorithmAnalysis.Graphs.Paths.Dijkstra` exposes the real RAM program and its signed reweighting results.

| Question | Source | Examples |
| --- | --- | --- |
| What can I reach and in which order? | [Traversal](Traversal/) | DFS, BFS, components, topological sorting, cycles and ancestor queries |
| Which vertices matter on a route? | [Condensation](Traversal/Condensation.lean) and [dominators](Traversal/DominatorTree.lean) | [Rewards collected once and mandatory visits](../../examples/Components.lean) |
| What happens after repeated moves? | [Successor queries](Traversal/Travel.lean) and [retrograde analysis](Traversal/Retrograde.lean) | [Distances along a successor path](../../examples/Travel.lean) and [winning or drawing moves](../../examples/Games.lean) |
| Which tasks can finish by a deadline? | [Topological tables](Paths/Topological.lean) | [Critical paths, makespan](../../examples/Schedules.lean) and path counts |
| How good is a path? | [Paths](Paths/) | Dijkstra, A*, Bellman–Ford, Johnson, Floyd–Warshall and bottlenecks |
| What changes if several flights tie? | [Sparse Dijkstra](../Advanced/SparseDijkstra.lean) and [route counts](../Advanced/RouteCounts.lean) | [Cheapest fares, hop ranges and a discount](../../examples/FlightRoutes.lean) |
| Which edges connect the vertices? | [Forests](Forests/) | Prim, Kruskal, [quick-find](Forests/QuickFind.lean), union by size and Borůvka certificates |
| How do orientation and ties affect the optimum? | [Arborescences](Forests/Arborescence.lean) and [second-best trees](Forests/SecondBest.lean) | [Directed weights and strict alternatives](../../examples/SpanningTrees.lean) |
| When are two vertices connected? | [First connection](Forests/MergeTime.lean) | [Road arrivals](../../examples/TreeHierarchy.lean) and [roads with lifetimes](../../examples/DisjointQueries.lean) |
| What is the cheapest way to disconnect the graph? | [Cuts](Cuts/) | Stoer–Wagner, Nagamochi–Ibaraki and sparse certificates |
| What can pass between terminals? | [Flow](Flow/) | Edmonds–Karp, residual methods and cut trees |
| Can every vertex meet its balance? | [Lower bounds](Flow/Circulation.lean) and [minimum cost flow](Flow/MinCost.lean) | [Circulations and shipments](../../examples/FlowBalances.lean) |
| Which pairs can be selected? | [Matching](Matching/) | Matching, vertex cover and assignment |
| Can a walk use every edge or vertex once? | [Tours](Tours/) | Euler trails and Hamiltonian paths and cycles |
| Which assignments satisfy the constraints? | [Constraints](Constraints/) | 2-SAT, [Horn rules](Constraints/Horn.lean), coloring, cliques and embeddings |

## Building a client

* [Rules](Rules/) gives interfaces for [edge lists](Rules/EdgeList.lean), [worklists](Rules/Expansion.lean), [label setting](Rules/Setting.lean) and [heap scans](Rules/Heap.lean). [EdgeArray](EdgeArray.lean) preserves edge identities, including parallel edges.
* For labelled trees, [TreeQueries](../../examples/TreeQueries.lean) works from child lists, subtree intervals and common ancestors. [TreeHierarchy](../../examples/TreeHierarchy.lean) uses [heavy chains](../Advanced/HeavyIndex.lean) to combine values along a path and [centroid decomposition](../Advanced/CentroidPaths.lean) to count paths of a given length.
* [Forward chaining](Constraints/Forward.lean) computes the least set closed under a list of rules. The [prerequisites example](../../examples/Prerequisites.lean) illustrates cycles, repeated premises and forbidden conclusions.
* [PriorityScan](PriorityScan/) implements the RAM scan shared by [Dijkstra](Paths/Dijkstra/), [maximum Prim](Forests/Prim/) and [Stoer–Wagner](Cuts/StoerWagner/). Its [array loader](PriorityScan/Load.lean) and [representation](PriorityScan/FlatArcs.lean) are independent of those clients.
* [Nagamochi–Ibaraki](Cuts/NagamochiIbaraki.lean) uses the [heap instructions](../RAM/HollowHeap/Program.lean). The [verification guide](../../docs/verification.md#upstream-programs) explains which graph theorems live in the pinned paper development.
* [Checked](Checked.lean) combines candidate algorithms with certificate tests and fallback solvers. Look for † in the catalog before using a result as a complexity guarantee.
