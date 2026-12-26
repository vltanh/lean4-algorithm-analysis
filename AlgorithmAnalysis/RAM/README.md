# Real RAM

`import AlgorithmAnalysis.RAM` gives program semantics, proof rules and verified data structures. The [array copy example](../../examples/ArrayCopy.lean) uses only `RAM.Loops` and `RAM.Charges`. Its proof counts instructions, then changes the price of each instruction.

## From program to cost

* [Model](Model.lean) defines natural and real registers, arrays, expressions, tests and programs. `Runs p s k t` means that `p` takes initial memory `s` to `t` in exactly `k` steps.
* [Logic](Logic.lean) proves determinism and gives rules for `Within p s T Q`. This says that execution stops within budget `T` in a memory satisfying `Q`. [Notation](Notation.lean) and [Loops](Loops.lean) support programs with counted loops.
* [Charges](Charges.lean) transfers a run to a bill with a surcharge for each executed instruction. [Dual](Dual.lean) compiles the supported real expressions and comparisons under a change of sign.
* [Lists](Lists.lean) gives linked list invariants. [HollowHeap](HollowHeap/) implements a priority queue with amortized costs.

## Graph clients

The [priority scan](../Graphs/PriorityScan/) and the [Nagamochi–Ibaraki cut programs](../Graphs/Cuts/NagamochiIbaraki.lean) import machine components. The RAM library has no graph dependency. [NOTICE](../../NOTICE) identifies the sources of the machine and heap proofs. The [complexity tables](../../docs/complexity.md) give the bounds for individual clients.
