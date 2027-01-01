module
public import AlgorithmAnalysis.Core.Aggregate
public import AlgorithmAnalysis.Core.Assign
public import AlgorithmAnalysis.Core.Binary
public import AlgorithmAnalysis.Core.Choice
public import AlgorithmAnalysis.Core.Comparison
public import AlgorithmAnalysis.Core.Complexity
public import AlgorithmAnalysis.Core.Constraints
public import AlgorithmAnalysis.Core.Cost
public import AlgorithmAnalysis.Core.Divide
public import AlgorithmAnalysis.Core.Eliminate
public import AlgorithmAnalysis.Core.Finite
public import AlgorithmAnalysis.Core.History
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Core.Ledger
public import AlgorithmAnalysis.Core.Minimize
public import AlgorithmAnalysis.Core.Parametric
public import AlgorithmAnalysis.Core.Permute
public import AlgorithmAnalysis.Core.Predicates
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Core.Threshold

/-!
# Cost and correctness without a prescribed input representation

`Measured` and `Joint` attach event counts to results. `Divide` checks
ranked recursion and `Measured.layers` checks a table recurrence.
`Measured.fill` permits lookups in any earlier cell. `Minimize.run`
charges trials and relates the best feasible candidate to the output.
`Measured.any` and `Measured.filter` charge the predicates they evaluate.
`Measured.eliminate` bounds passes that remove pending candidates.
`Permute` and `Assign` search permutations and finite domain assignments.
`Measured.cheaper` chooses between budgets for the same postcondition.
`Boundary.priced` optimizes with a measured decision procedure.
`Measured.simulate_exact` transports a potential along a state simulation.
`Bounds.Verifies` connects specifications to Mathlib growth bounds.
-/
