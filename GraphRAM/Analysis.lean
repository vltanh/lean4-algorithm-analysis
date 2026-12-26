module
public import GraphRAM.Analysis.Core
public import GraphRAM.Analysis.Setting
public import GraphRAM.Analysis.Expansion
public import GraphRAM.Analysis.Heap
public import GraphRAM.Analysis.Traversal
public import GraphRAM.Analysis.Reachability
public import GraphRAM.Analysis.Relaxation

/-!
# Graph algorithm analysis

Use `Measured` for event counts and `Analysis.Invariant` for real RAM scans.
`Analysis.Expansion.run_spec` lifts a row update to a schedule with duplicates.
`Analysis.traverse_spec` supplies a work-list budget for binary distances.
`Analysis.pass_exact` counts relaxation attempts for an arbitrary vertex order.
-/
