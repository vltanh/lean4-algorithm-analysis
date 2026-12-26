module
public import GraphRAM.Analysis.Frontiers
public import GraphRAM.Analysis.Blocks
public import GraphRAM.Analysis.Divide
public import GraphRAM.Analysis.Tabulate
public import GraphRAM.Analysis.Permute
public import GraphRAM.Analysis.Complexity

/-!
# Cost and correctness without a prescribed input representation

`Measured` and `Joint` attach event counts to results. `Divide` checks
ranked recursion, `Measured.layers` checks a table recurrence and `Permute`
searches partial assignments. `Analysis.Verifies` connects specifications
to Mathlib growth bounds. `Profile` handles several possible outcomes and
finite transition systems.
-/
