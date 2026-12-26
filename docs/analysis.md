# Proving correctness and cost for a graph algorithm

[Working client](../scripts/Example.lean) · [Public import](../GraphRAM/Analysis.lean) · [Results](results.md)

## Import from Lake

Use the toolchain in [`lean-toolchain`](../lean-toolchain). In a neighboring project's `lakefile.toml`, a local dependency can point to this checkout.

```toml
[[require]]
name = "GraphRAM"
path = "../lean4-graph-ram"
```

For a published revision, replace `path` with `git = "https://github.com/vltanh/lean4-graph-ram.git"` and set `rev` to the desired commit. Run `lake update GraphRAM` in the consuming project. An algorithm client imports `GraphRAM.Analysis` or a focused module below. The library has no Palomar import.

| Import | Use |
| --- | --- |
| `GraphRAM.Analysis.Cost` | Account for an event type, compose postconditions and prove a fold bound. |
| `GraphRAM.Analysis.Expansion` | Process a schedule with duplicate requests and a caller-defined row update. |
| `GraphRAM.Analysis.Traversal` | Count queue events of stack, breadth-first and binary-length search. |
| `GraphRAM.Analysis.Reachability` | Relate adjacency lists to an arbitrary relation or Mathlib simple graph. |
| `GraphRAM.Analysis.Relaxation` | Measure an arbitrary relaxation order or combine signed passes and propagation. |
| `GraphRAM.Analysis.Heap` | Apply the real RAM scan to a key rule and an invariant. |
| `GraphRAM` | Import the full library, including forests, flows, matching and applications. |

## Start from an existing search

Supply a numbering `e : V ≃ Fin n`. For adjacency lists `a : Bucket.Row n`, prove `Analysis.Represents e a r` by showing that `e y ∈ a (e x) ↔ r x y`. Arbitrary row order, duplicates, directed edges and loops are allowed. If the relation is decidable, `rows e r` constructs rows by enumeration and `rows_spec` discharges the obligation.

```lean
import GraphRAM.Analysis

open GraphRAM GraphRAM.Analysis

example {V : Type} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) (x y : V) :
    (query e (rows e G.Adj) x y).Ensures
      (1 + Bucket.arcs ⟨rows e G.Adj, fun _ => []⟩)
      (fun yes => yes = true ↔ G.Reachable x y) :=
  simpleGraph_spec G e x y
```

The budget begins with represented rows. To reuse the rows across many requests, construct them outside the query loop. [`Example.many_spec`](../scripts/Example.lean) combines `Represents.query_spec` with `Measured.batch_spec`. The result is a `List.Forall₂` relation, so each answer corresponds to its own input, even with repetitions.

## Charge the operations you want to count

[`Measured u α`](../GraphRAM/Analysis/Cost.lean) has a value of type `α` and a natural cost. Pick `u` to name the unit. A binder requires the continuation to use the same unit. Use `reprice` to give an event an explicit price in a target unit.

| Goal | Rule | Obligation |
| --- | --- | --- |
| Preserve an answer while relaxing its contract | `Ensures.weaken` | Increase the budget and derive the weaker postcondition. |
| Transform the return value | `Ensures.map` | Show the new postcondition on the transformed value. Mapping charges no events. |
| Sequence dependent phases | `Ensures.bind` | Use the prior postcondition to establish the next budget and result. |
| Run independent inputs in order | `batch_exact`, `batch_spec` | Pay the sum of individual costs or prove a budget per input. |
| Instrument a fold | `count_exact`, `fold_exact` | Charge once per element or show that a step's charge depends only on the element. |
| Convert units | `Ensures.reprice` | Supply a natural multiplier. Its interpretation as a physical price requires a separate justification. |

An instrumented function can have a zero count while performing work outside the event model. A proof about native execution would require a semantics for that execution.

## Amortize repeated visits

[`Expansion.run`](../GraphRAM/Analysis/Expansion.lean) takes rows `V → List E`, an update `σ → V → E → σ`, a pending set, a state and a schedule. The caller chooses the edge payload and state. A request consumes one event. When the vertex is pending, the procedure erases it and charges one more event per row entry, including duplicates.

For a property `I p s`, prove it initially and after folding one pending row with `update`. `Expansion.run_spec` supplies agreement with the ordinary fold, the final invariant and the inequality

$$
C + \sum_{v\in P_{\rm end}} \lvert a(v)\rvert
\leq \sum_{v\in P_{\rm start}} \lvert a(v)\rvert + \lvert L\rvert .
$$

[`Expansion.pending_eq`](../GraphRAM/Analysis/Expansion.lean) identifies the remaining set as the initial set minus the vertices requested by $L$. A second phase can spend this remaining potential. In [`Example.phase`](../scripts/Example.lean), requests `[0,0,2]` scan row zero once and leave row one pending.

For a different state machine, apply `Measured.amortized`. Prove that each measured step returns the ordinary next state, preserves the invariant and satisfies $c+\Phi(s')\le\Phi(s)+b(x)$. Induction gives the full fold's value and invariant with a total charge bounded by the initial potential plus the sum of the budgets less the final potential.

## Mix relaxation and queue costs

A `Closure.Input n` is a table of optional integer weights. `none` means no arc. [`Analysis.pass_exact`](../GraphRAM/Analysis/Relaxation.lean) proves that an instrumented scan returns the ordinary row. Its exact cost is the sum of the outdegrees in the supplied order. Rows skipped cost nothing and repeated rows incur repeated costs. With a topological permutation, `dag_spec` gives exactly $M$ visits and the shortest-path postcondition.

```lean
import GraphRAM.Analysis

open GraphRAM GraphRAM.Analysis

inductive Work | tick

example {n : ℕ} (g : Closure.Input n) (s : Fin n) :
    (pricedSigned Work 2 3 g s).Ensures (2 * (n * arcCount g) + 3 * (n + arcCount g))
      (fun d => Closure.Exact g d s) :=
  pricedSigned_spec Work 2 3 g s
```

This assigns two units to every attempted relaxation and three to every stack removal. `pricedSigned_exact` gives the actual charge in terms of the final improvements and the outgoing entries at vertices reached from them. `signed_spec` counts only relaxations. Neither counts the enumeration of matrix entries, the row comparison or result materialization.

## Use a real RAM instruction bound

[`Analysis.Invariant`](../GraphRAM/Analysis/Heap.lean) exposes the state of a [priority scan](../GraphRAM/Engine/Model.lean). Choose a rule built from the source key, destination key, arc weight, constants and addition. Write an assertion `I X r p` on pending vertices, keys and parents.

1. Prove `init` for all initial parent arrays and keys agreeing with the seeds on valid indices.
2. Prove `step` for any pending maximizer and the ordered batch of outgoing offers. The batch states the effects on keys and parents independently of heap pointers.
3. Establish `Engine.Input G m` for the represented network and memory. Apply `Invariant.run` and derive the desired result from `I ∅ r p`. Use `Invariant.fine` if expressions and comparisons should carry the syntax-based fee.

[Seed propagation](../GraphRAM/Engine/Propagation.lean) is a worked client. Its rule `.src` offers the extracted key unchanged. A path witnesses each key and every settled arc has nondecreasing labels. At termination these facts identify the maximum reachable seed. The machine theorem includes heap maintenance. It assumes the linked adjacency representation. To include building it, compose a loader and its postcondition with `Analysis.sequence`.

The direct [Dijkstra](../GraphRAM/Engine/Dijkstra.lean) and [Stoer–Wagner](../GraphRAM/Engine/StoerWagner.lean) programs start from flat arrays. See the [result guide](results.md) for their input hypotheses and numerical bounds.
