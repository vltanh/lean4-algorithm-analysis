# Hollow heap on the real RAM

[Programs](Program.lean) · [Interface and proofs](../HollowHeap.lean) · [Priority queue bounds](../../../docs/complexity.md#priority-queues)

`IsHeap B s X κ Φ` represents the set of items `X` and keys `κ` in memory `s`. The heap may create at most `B` nodes over its lifetime. The potential `Φ` holds credits for later operations. Both insertion and increasing a key allocate a fresh node.

| Operation | Theorem | Instruction budget |
| --- | --- | --- |
| Initialize | `heapInit_spec` | $20(B+1)$ with $B=N+M$ and initial potential zero |
| Insert a fresh item | `heapInsert_spec` | At most $18$ steps and a deposit of $18$ credits |
| Increase a key | `heapIncrease_spec` | At most $87$ steps and a deposit of $87$ credits |
| Find and delete a maximum | `heapDeleteMax_spec` | At most $92(\lfloor\log_2 B\rfloor+1)$ steps after accounting for the change in potential |

## Why deletion is affordable

An increase moves the item to a new node. The former node becomes hollow and keeps at most two children. Deletion removes hollow roots, links the remaining roots until their ranks are distinct, and searches for a maximum. Its node becomes hollow for the next deletion. The potential accounts for roots, hollow nodes and the children of hollow nodes.

* [Trees](Trees.lean) establishes the key order and tree invariants.
* [Rank](Rank.lean) bounds ranks by counting nodes of each rank.
* [Slots](Slots.lean) verifies the rank-indexed table used for linking roots.
* [Heap](Heap.lean) relates the representation, items and potential.
* [DeleteMax](DeleteMax.lean) verifies the deletion loops.

The structure follows the multi-root version of [Hansen, Kaplan, Tarjan and Zwick, *Hollow heaps*](https://doi.org/10.1145/3093240). [Fredman and Tarjan, *Fibonacci heaps and their uses in improved network optimization algorithms*](https://doi.org/10.1145/28869.28874) give the classical priority queue bounds used in network optimization. The [priority scan](../../Graphs/PriorityScan/Program.lean) uses the bound on lifetime allocations to price a sequence of heap operations.
