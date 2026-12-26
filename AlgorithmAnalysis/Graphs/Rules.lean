module
public import AlgorithmAnalysis.Core
public import AlgorithmAnalysis.Graphs.Rules.EdgeList
public import AlgorithmAnalysis.Graphs.Rules.Expansion
public import AlgorithmAnalysis.Graphs.Rules.Heap
public import AlgorithmAnalysis.Graphs.Rules.Reachability
public import AlgorithmAnalysis.Graphs.Rules.Setting

/-!
# Graph algorithm analysis

Use `Measured` for event counts and `Bounds.Invariant` for real RAM scans.
`Bounds.Expansion.run_spec` lifts a row update to a schedule with duplicates.
`EdgeList.batch` separates row insertions from stack requests in a batch.
`Bounds.traverse_spec` supplies a work-list budget for binary distances.
-/
