module
public import GraphRAM.Analysis.Choice
public import GraphRAM.Analysis.Frontiers
public import GraphRAM.Analysis.Optimize
public import GraphRAM.Analysis.Divide
public import GraphRAM.Analysis.Tabulate
public import GraphRAM.Analysis.Permute
public import GraphRAM.Analysis.Constraints
public import GraphRAM.Analysis.Complexity
public import GraphRAM.Analysis.Ledger

/-!
# Cost and correctness without a prescribed input representation

`Measured` and `Joint` attach event counts to results. `Divide` checks
ranked recursion and `Measured.layers` checks a table recurrence.
`Permute` and `Assign` search permutations and finite domain assignments.
`Measured.cheaper` chooses between budgets for the same postcondition.
`Boundary.priced` optimizes with a measured decision procedure.
`Measured.simulate_exact` transports a potential along a state simulation.
`Analysis.Verifies` connects specifications to Mathlib growth bounds.
`Profile` summarizes alternatives, optimizes price families and classifies
finite transition systems.
-/
