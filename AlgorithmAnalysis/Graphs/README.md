# Graph algorithms

[Problem catalog](../../docs/algorithms.md#graph-algorithms) · [Complexity tables](../../docs/complexity.md#graph-algorithms) · [Edge-list example](../../examples/Reachability.lean)

Choose a problem, then a representation. For example, `import AlgorithmAnalysis.Graphs.Paths.Dijkstra` exposes the real RAM program and its signed reweighting results.

| Question | Source | Examples |
| --- | --- | --- |
| What can I reach and in which order? | [Traversal](Traversal/) | DFS, BFS, components, topological sorting, cycles and ancestor queries |
| How good is a path? | [Paths](Paths/) | Dijkstra, A*, Bellman–Ford, Johnson, Floyd–Warshall and bottlenecks |
| Which edges connect the vertices? | [Forests](Forests/) | Prim, Kruskal, disjoint sets and Borůvka certificates |
| What is the cheapest way to disconnect the graph? | [Cuts](Cuts/) | Stoer–Wagner, Nagamochi–Ibaraki and sparse certificates |
| What can pass between terminals? | [Flow](Flow/) | Edmonds–Karp, residual methods and cut trees |
| Which pairs can be selected? | [Matching](Matching/) | Matching, vertex cover and assignment |
| Can a walk use every edge or vertex once? | [Tours](Tours/) | Euler trails and Hamiltonian paths and cycles |
| Which assignments satisfy the constraints? | [Constraints](Constraints/) | 2-SAT, coloring, cliques and embeddings |

## Building a client

* [Rules](Rules/) gives interfaces for [edge lists](Rules/EdgeList.lean), [worklists](Rules/Expansion.lean), [label setting](Rules/Setting.lean) and [heap scans](Rules/Heap.lean). [EdgeArray](EdgeArray.lean) preserves edge identities, including parallel edges.
* [PriorityScan](PriorityScan/) implements the RAM scan shared by [Dijkstra](Paths/Dijkstra/), [maximum Prim](Forests/Prim/) and [Stoer–Wagner](Cuts/StoerWagner/). Its [array loader](PriorityScan/Load.lean) and [representation](PriorityScan/FlatArcs.lean) are independent of those clients.
* [Nagamochi–Ibaraki](Cuts/NagamochiIbaraki.lean) uses the [heap instructions](../RAM/HollowHeap/Program.lean). The [verification guide](../../docs/verification.md#upstream-programs) explains which graph theorems live in the pinned paper development.
* [Checked](Checked.lean) combines candidate algorithms with certificate tests and fallback solvers. Look for † in the catalog before using a result as a complexity guarantee.
