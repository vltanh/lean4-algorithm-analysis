module
public import AlgorithmAnalysis.Core.Choice
public import AlgorithmAnalysis.Profile
public import AlgorithmAnalysis.Core.Divide
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Core.Permute
public import AlgorithmAnalysis.Core.Constraints
public import AlgorithmAnalysis.Core.Complexity
public import AlgorithmAnalysis.Core.Ledger

/-!
# Cost and correctness without a prescribed input representation

`Measured` and `Joint` attach event counts to results. `Divide` checks
ranked recursion and `Measured.layers` checks a table recurrence.
`Permute` and `Assign` search permutations and finite domain assignments.
`Measured.cheaper` chooses between budgets for the same postcondition.
`Boundary.priced` optimizes with a measured decision procedure.
`Measured.simulate_exact` transports a potential along a state simulation.
`Bounds.Verifies` connects specifications to Mathlib growth bounds.
`Profile` summarizes alternatives, optimizes price families and classifies
finite transition systems.
-/
