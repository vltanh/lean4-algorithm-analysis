# Proving an answer and a cost bound

[Run the examples](../examples/) · [Algorithms by problem](algorithms.md) · [Complexity tables](complexity.md) · [Results](results.md) · [Theorem index](theorems.md)

Use this library when the claim you need includes a **guarantee for arbitrary inputs**. You specify the operations that matter, prove the answer and the charge together, and use that contract in the next stage. A developer can bound the number of requests sent by a batch. A student can compare two search strategies under the same cost model. A verifier can prove that a program meets every budget in a contract even when its executions make different choices.

| I have… | I need… | Recommended entry point |
| --- | --- | --- |
| A familiar problem | A function and a theorem ready to apply | [Catalog](algorithms.md), then the specific module |
| A new recursive function | One answer and a count of comparisons, visits or calls | [`Measured`](../AlgorithmAnalysis/Core/Cost.lean) and [early exit](../examples/EarlyExit.lean) |
| Several types of work | Costs that can be repriced independently | [`Joint`](../AlgorithmAnalysis/Core/Joint.lean) and [filtering](../examples/TwoCosts.lean) |
| Different algorithms giving the same answer | A choice with a predictable budget | [`Measured.cheaper`](../AlgorithmAnalysis/Core/Choice.lean) and [preprocessing](../examples/Preprocessing.lean) |
| A set of possible decisions at each step | A best feasible plan and the cost of finding it | [Table entries and candidates](#use-earlier-entries-to-find-an-optimum) and [planning](../examples/Planning.lean) |
| An index that changes between queries | An invariant I can pass from one operation to the next | [Updating an index](#update-an-index) and [range sums](../examples/RangeSums.lean) |
| Different indexes for the same query | Agreement of answers and counts | [Range selection](#compare-indexes-through-a-shared-specification) and [rank queries](../examples/RankQueries.lean) |
| A representation with deferred work | A bound on the whole sequence of updates | [Potential and simulation rules](../AlgorithmAnalysis/Core/Ledger.lean) |
| Multiple possible executions or alternative limits | An exact set of maximal costs | [`Profile`](../AlgorithmAnalysis/Profile.lean) and [budgets](../examples/Budgets.lean) |
| A loop over registers and arrays | A bound that includes control flow | [RAM rules](../AlgorithmAnalysis/RAM/) and [array copy](../examples/ArrayCopy.lean) |
| A graph | Reachability, paths or a weighted scan | [Edge-list example](../examples/Reachability.lean) and [representations](layout.md#choosing-a-representation) |

If the question concerns elapsed seconds, cache misses or allocation by a particular compiler, an abstract comparison count alone cannot answer it. The library's [RAM](../AlgorithmAnalysis/RAM/Logic.lean) and [matrix machine](../AlgorithmAnalysis/Graphs/Paths/MatrixRAM.lean) give instruction bounds for their specified semantics. A separate connection to actual hardware would be required.

## Run a first example

From the repository root with Elan installed, run

```bash
lake exe cache get
lake build AlgorithmAnalysis
lake env lean examples/Start.lean
```

The [sort example](../examples/Start.lean) prints both a value and a comparison count. The theorem `insertion_spec xs` is a proof. Use `(insertion_spec xs).1` for the bound or `(insertion_spec xs).2` for the answer property. The [examples guide](../examples/README.md) explains the input, output and cost unit of each runnable file.

## Import from Lake

Use the toolchain in [`lean-toolchain`](../lean-toolchain). In a neighboring project's `lakefile.toml`, a local dependency can point to this checkout.

```toml
[[require]]
name = "AlgorithmAnalysis"
path = "../lean4-algorithm-analysis"
```

To use GitHub instead, replace `path` with `git = "https://github.com/vltanh/lean4-algorithm-analysis.git"` and set `rev` to the desired commit. Run `lake update AlgorithmAnalysis` in the consuming project. Use `lake build AlgorithmAnalysis` before checking a standalone file with `lake env lean MyFile.lean`. Standard Lean files can copy any complete snippet on this page. In a file starting with `module`, include a `meta import` for modules whose definitions are used in `#eval` or `#guard`, as in the examples. The [source map](../AlgorithmAnalysis/) shows the dependencies between subjects.

| Import | Use |
| --- | --- |
| `AlgorithmAnalysis` | Use the whole library in a single import. |
| `AlgorithmAnalysis.Graphs` | Work with traversal, paths, forests, cuts and matchings. |
| `AlgorithmAnalysis.Sequences` | Search, sort, process strings and construct prefix codes. |
| `AlgorithmAnalysis.DataStructures` | Use queues, counters, trees and leftist heaps. |
| `AlgorithmAnalysis.DynamicProgramming` | Compute table entries, optimize cuts and matrix chains, align sequences, pack items and schedule jobs. |
| `AlgorithmAnalysis.Profile` | Compare sets of costs, optimize prices or classify finite systems. |
| `AlgorithmAnalysis.Core` | Compose costs, verify recurrences, choose budgets and reason about potentials. |
| `AlgorithmAnalysis.Graphs.Rules` | Import the core and the graph-specific rules. |
| `AlgorithmAnalysis.Core.Joint` | Count events separately and charge a monotone price. |
| `AlgorithmAnalysis.Core.Complexity` | Transfer exact budgets to Mathlib asymptotic bounds. |
| `AlgorithmAnalysis.Core.Choice` | Choose a strategy and batch inputs under a uniform bound. |
| `AlgorithmAnalysis.Graphs.Rules.EdgeList` | Convert a list of directed arcs to rows and answer queries. |
| `AlgorithmAnalysis.Core.Cost` | Account for an event type, compose postconditions and prove a fold bound. |
| `AlgorithmAnalysis.Graphs.Rules.Expansion` | Process a schedule with duplicate requests and a caller-defined row update. |
| `AlgorithmAnalysis.Graphs.Traversal.Cost` | Count queue events of stack, breadth-first and binary-length search. |
| `AlgorithmAnalysis.Graphs.Rules.Reachability` | Relate adjacency lists to an arbitrary relation or Mathlib simple graph. |
| `AlgorithmAnalysis.Graphs.Paths.Relaxation` | Measure an arbitrary relaxation order or combine signed passes and propagation. |
| `AlgorithmAnalysis.Graphs.Rules.Heap` | Apply the real RAM scan to a key rule and an invariant. |
| `AlgorithmAnalysis.RAM` | Define programs, prove execution bounds, reprice instructions or use the hollow heap. |

## Write a measured function

Decide first what a single event is. Suppose a request scans a list of IDs until a match. Charge one equality test for every item inspected. The event type makes this unit visible in signatures. A computation with `pure` returns an answer at zero cost. `Measured.tick` returns its argument and charges one event. The `do` block adds charges on the branch that actually runs.

```lean
import AlgorithmAnalysis.Core.Cost

open AlgorithmAnalysis

inductive Comparison | equality

def contains (key : Nat) : List Nat → Measured Comparison Bool
  | [] => pure false
  | x :: xs => do
    let hit ← Measured.tick Comparison (key == x)
    if hit then return true
    contains key xs

#eval contains 7 [7, 2, 7, 3]
#eval contains 7 [2, 3, 7, 5]
#guard (contains 7 [2, 3, 5, 8]).cost == 4

theorem contains_spec (key : Nat) (xs : List Nat) :
    (contains key xs).Ensures xs.length (fun found => found = true ↔ key ∈ xs) := by
  induction xs with
  | nil => simp [contains, Measured.Ensures]
  | cons x xs ih =>
    by_cases h : key = x
    · simp [contains, Measured.Ensures, h]
    · obtain ⟨cost, correct⟩ := ih
      simp [contains, Measured.Ensures, h, correct, Nat.add_comm, cost]
```

The first call uses one test, the next uses three. The proof handles both with the same upper bound. In the miss branch, `cost` bounds the recursive call and `correct` says what its answer means. The [complete file](../examples/EarlyExit.lean) derives the exact first-position formula, a batch theorem and a linear asymptotic bound.

To adapt this code, change the input and result types, put `tick` at the operation you want to count and write the postcondition in terms of the original input. Leave costs explicit for expensive helpers. `Measured.pay Comparison k` records $k$ events when you already have a justified count. Mapping an uninstrumented function over the answer is free in this model.

## Start from a graph

For edges numbered by `Fin n` no separate indexing proof is needed. Build rows in the given order. Each occurrence contributes one insertion. Querying a vertex against itself succeeds by the empty path.

```lean
import AlgorithmAnalysis.Graphs.Rules.EdgeList

open AlgorithmAnalysis.EdgeList

def roads : Edges 4 := [(0, 1), (0, 1), (1, 2)]
def requests : Edges 4 := [(0, 2), (2, 0), (3, 3)]
def answer := batch roads requests

#eval answer.report [.insert, .pop]
#guard answer.value == [true, false, true]
#guard answer.cost .insert == 3
#guard answer.cost .pop == 6

example {n : Nat} (es : Edges n) (x y : Fin n) :
    (reachable es x y).value = true ↔ Path es x y :=
  (reachable_spec es x y).2
```

An edge list is directed. For an undirected query include both orientations. The pair `(0,1)` in `roads` occurs twice. The stack processes both copies even though it expands vertex 1 only once. On $m$ edges and $q$ queries, [`batch_spec`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean) gives $m$ row insertions and at most $q(1+m)$ pops. [`batch_exact`](../AlgorithmAnalysis/Graphs/Rules/EdgeList.lean) identifies the answers and the actual pop sum. Calling `reachable` alone reports the search cost. Allocation and indexing are outside this model.

### Vertices with a different type

Supply a numbering `e : V ≃ Fin n`. For adjacency lists `a : Bucket.Row n`, prove `Bounds.Represents e a r` by showing that `e y ∈ a (e x) ↔ r x y`. Arbitrary row order, duplicates, directed edges and loops are allowed. If the relation is decidable, `rows e r` constructs rows by enumeration and `rows_spec` discharges the obligation.

```lean
import AlgorithmAnalysis.Graphs.Rules

open AlgorithmAnalysis AlgorithmAnalysis.Bounds

example {V : Type} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin n) (x y : V) :
    (query e (rows e G.Adj) x y).Ensures
      (1 + Bucket.arcs ⟨rows e G.Adj, fun _ => []⟩)
      (fun yes => yes = true ↔ G.Reachable x y) :=
  simpleGraph_spec G e x y
```

The budget begins with represented rows. To reuse the rows across many requests, construct them outside the query loop. [`Example.many_spec`](../scripts/Example.lean) combines `Represents.query_spec` with `Measured.batch_spec`. The result is a `List.Forall₂` relation, so each answer corresponds to its own input, even with repetitions.

## Charge the operations you want to count

[`Measured u α`](../AlgorithmAnalysis/Core/Cost.lean) has a value of type `α` and a natural cost. Pick `u` to name the unit. A binder requires the continuation to use the same unit. Use `reprice` to give an event an explicit price in a target unit.

| Goal | Rule | Obligation |
| --- | --- | --- |
| Preserve an answer while relaxing its contract | `Ensures.weaken` | Increase the budget and derive the weaker postcondition. |
| Transform the return value | `Ensures.map` | Show the new postcondition on the transformed value. Mapping charges no events. |
| Sequence dependent phases | `Ensures.bind` | Use the prior postcondition to establish the next budget and result. |
| Run independent inputs in order | `batch_exact`, `batch_spec` | Pay the sum of individual costs or prove a budget per input. |
| Instrument a fold | `count_exact`, `fold_exact` | Charge once per element or show that a step's charge depends only on the element. |
| Convert units | `Ensures.reprice` | Supply a natural multiplier. Its interpretation as a physical price requires a separate justification. |

An instrumented function can have a zero count while performing work outside the event model. A proof about native execution would require a semantics for that execution.

## Choose a strategy for many requests

Suppose each query asks for the frequency of a key. A full scan for each of $q$ queries on $n$ records always performs $qn$ comparisons. Sorting first costs at most $nd+1-2^d$ comparisons for $d=\lceil\log_2 n\rceil$, with $d=0$ when $n=0$. The sorted array supports two boundary searches at a cost of at most $2\lceil\log_2(n+1)\rceil$ per query.

```lean
import AlgorithmAnalysis.Sequences.Frequency

open AlgorithmAnalysis.Frequency

def records := (List.range 64).map (· % 10)
def keys := [0, 1, 5, 8, 11, 0, 9]

#eval adaptive records keys
#guard (linear records keys).cost == 448
#guard (indexed records keys).cost == 368

example (xs qs : List Nat) :
    (adaptive xs qs).cost ≤ qs.length * xs.length :=
  (adaptive_spec xs qs).1.trans (min_le_left _ _)
```

[`Measured.cheaper`](../AlgorithmAnalysis/Core/Choice.lean) takes budget numbers and delayed computations, written `fun _ => …` in Lean. The delay prevents running both algorithms to make the choice. Prove exactly the same result property for both alternatives. `cheaper_spec` gives that property with the smaller budget. The selector compares upper bounds, so either method can outperform its own estimate. The [preprocessing example](../examples/Preprocessing.lean) uses a strict inequality to prove when sorting must save comparisons.

## Update an index

An update proof can return the precondition needed by the next query. For an inventory correction, `Fenwick.build_spec` relates stored cells to a signed array. The update returns a proof about the same cells with the underlying sequence changed at one position. The query theorem uses that proof for any valid interval.

```lean
import AlgorithmAnalysis.DataStructures.Fenwick

open AlgorithmAnalysis

example (a : Array ℤ) (i : ℕ) (δ : ℤ) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ a.size) :
    let corrected := (Fenwick.add (Fenwick.build a).value i δ).value
    (Fenwick.query corrected l r).cost = RankCarry.pop l + RankCarry.pop r := by
  have built := (Fenwick.build_spec a).1
  have updated := (built.add_spec i δ).1
  exact (updated.query_spec hl hr).2.1
```

Here `pop` counts set bits. The exact number of reads depends only on the interval endpoints, so a correction can change the sum without changing the query cost. [`corrected_sum`](../examples/RangeSums.lean) projects the value guarantee from the same query theorem. Construction counts additions and updates count writes. Keep these quantities separate until you have a reason to assign relative prices.

For a changing string dictionary, [`read_back`](../examples/TextSearch.lean) instead rewrites a lookup to the abstract binding, then uses the insertion theorem. To compare implementations, [`agree`](../examples/TextSearch.lean) uses uniqueness of the first match to equate the outputs of different scans.

## Compare indexes through a shared specification

A wavelet tree partitions a list at each level and records prefix ranks. A persistent frequency tree saves a root after each insertion. Both can select the key of rank $k$ in the slice $[l,r)$. We can compare them without relating the nodes of one tree to the nodes of the other.

For keys below $2^h$, each query makes $h$ branch decisions. The common predicate [`RangeRank.Selects`](../AlgorithmAnalysis/DataStructures/RangeRank.lean) says that a threshold $i$ has at most $k$ keys strictly below it if and only if $i$ is at most the answer. This determines the answer even with ties. Apply the predicate at each proposed answer to get both inequalities.

```lean
import AlgorithmAnalysis.DataStructures.Wavelet
import AlgorithmAnalysis.DataStructures.FrequencyVersions

open AlgorithmAnalysis

example {h : ℕ} {xs : List ℕ} (bound : RangeRank.Bounded h xs)
    {l r k : ℕ} (lr : l ≤ r) (hr : r ≤ xs.length) (hk : k < r-l) :
    let a := Wavelet.query (Wavelet.build h xs).value h l r k
    let b := FrequencyVersions.query (FrequencyVersions.build h xs).value h l r k
    a.value = b.value ∧ a.cost = b.cost := by
  have wa := Wavelet.query_spec (Wavelet.build_spec h xs).1 bound lr hr hk
  have fr := FrequencyVersions.query_spec (FrequencyVersions.build_spec h xs).1 bound lr hr hk
  exact ⟨wa.1.unique fr.1, wa.2.trans fr.2.symm⟩
```

The first projection of each build theorem supplies the representation invariant. Each query theorem then gives the selection predicate and the exact charge. The construction costs have different units, $nh$ threshold comparisons for the wavelet tree and $n(h+1)$ nodes allocated for the prefix versions. [RankQueries.lean](../examples/RankQueries.lean) runs both builds on a list with repeated prices.

## Keep event types separate

A filter tests each input and copies only the items it accepts. If downstream users might apply different prices to these operations, keep a vector until you know the price.

```lean
import AlgorithmAnalysis.Core.Joint

open AlgorithmAnalysis
inductive Event | test | copy deriving DecidableEq, Repr

def keep (x : Nat) : Joint Event (Option Nat) := do
  let ok ← Joint.tick .test (decide (x ≥ 10))
  if ok then Joint.tick .copy (some x) else pure none

#eval (keep 4).report [.test, .copy]
#eval (keep 12).report [.test, .copy]
#guard ((keep 12).charge Unit (fun c => c .test + 5 * c .copy)).cost == 6
```

A rejected record pays for the test only. An accepted record pays for the test and a copy. The [full example](../examples/TwoCosts.lean) proves the exact price $an+bv$ for any list with $n$ entries and $v$ retained items, where $a,b$ are the chosen prices.

* `Joint.atEvent i x` places an existing scalar measurement `x` at coordinate `i`.
* `Joint.Ensures.charge` turns a componentwise bound into a scalar bound for any monotone price.
* `Joint.charge_bind` allows fixed nonnegative linear prices to be charged phase by phase. With a capped price, first add the vectors, then apply the cap. For example, charging only the first read across a whole job gives one unit even if multiple phases read.

## State asymptotic complexity

[`Bounds.Verifies l f P b`](../AlgorithmAnalysis/Core/Complexity.lean) asks for `P x (f x).value` at every input and for the cost function to be $O(b)$ along a Mathlib filter `l`. A filter can describe an input size tending to infinity or a particular family of instances. It only affects the growth statement. Use `Verifies.of_ensures` when you already have a pointwise bound and `Verifies.of_budget` when the bound needs an asymptotic simplification.

```lean
import AlgorithmAnalysis.Core.Complexity

open AlgorithmAnalysis AlgorithmAnalysis.Bounds

def visit (n : Nat) :=
  Measured.count Unit (fun s _ => s + 1) 0 (List.range n)

example : Verifies Filter.atTop visit (fun n answer => answer = n) id := by
  apply Verifies.of_ensures
  intro n
  have steps (xs : List Nat) (s : Nat) :
      xs.foldl (fun t _ => t + 1) s = s + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, List.length_cons, ih]; omega
  simp [visit, Measured.count_exact, Measured.Ensures, steps]
```

`OrderBound.tight` combines matching upper and lower growth bounds into a Θ statement. [`Client.linear`](../scripts/Client.lean) works uniformly for each fixed vector of prices. The equivalence `Bounds.all_prices` applies to a fixed finite counter type. Per-coordinate growth bounds by a common function give a bound for each fixed nonnegative linear price, and unit prices recover individual bounds.

## Choose a proof rule for the control flow

| Algorithm shape | Local obligation | Worked use |
| --- | --- | --- |
| [Ranked recursion](../AlgorithmAnalysis/Core/Divide.lean) | Prove that each child decreases the rank. Bound construction and joining using the child postconditions. | [Mergesort and quicksort](../AlgorithmAnalysis/Sequences/Ordering.lean) |
| [A search or filter](../AlgorithmAnalysis/Core/Predicates.lean) | Bound each predicate call. Account for early exit in a search or sum the charges of all tests in a filter. | [Cycle detection](../AlgorithmAnalysis/Graphs/Traversal/Connectivity.lean) |
| [A finite set filter](../AlgorithmAnalysis/Core/Finite.lean) | Give the charge for each distinct input. The sum is independent of enumeration order. | [Pareto pruning](../AlgorithmAnalysis/Profile/Work.lean) |
| [Shrinking passes](../AlgorithmAnalysis/Core/Eliminate.lean) | Bound a pass by the current size and prove it stops or decreases that size. | [Topological scheduling](../examples/Elimination.lean) |
| [A rectangular table](../AlgorithmAnalysis/Core/Tabulate.lean) | Specify the function at each index. `materialize` charges a row and `matrix` charges all rows. | [Shared deletion tables](../AlgorithmAnalysis/Graphs/Traversal/Lowlink.lean) |
| [A table of layers](../AlgorithmAnalysis/Core/Tabulate.lean) | Establish the base row and one step from any correct previous row. The cost sums over the charged cells. | [Pascal’s triangle](../examples/Layers.lean) |
| [Tables with earlier entries](../AlgorithmAnalysis/Core/History.lean) | Given the invariant at all smaller indices, prove it and the charge at the next index. | [Matrix chains](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean) |
| [Minimizing a score](../AlgorithmAnalysis/Core/Minimize.lean) | Prove each candidate feasible and show how to match or improve an arbitrary feasible solution. | [Exact change and cutting](../examples/Planning.lean) |
| [Repeated interval queries](../AlgorithmAnalysis/DataStructures/RangeIndex.lean) | Define associative summaries with an identity. Prove that the product of encoded entries has the meaning you need. | [Maximum subarray with updates](../examples/Intervals.lean) |
| [Suffix tables](../AlgorithmAnalysis/DynamicProgramming/Grid.lean) | Prove the empty boundaries and a cell rule depending on adjacent suffixes. | [Alignment, LCS and SCS](../AlgorithmAnalysis/DynamicProgramming/Grid.lean) |
| [Permutations](../AlgorithmAnalysis/Core/Permute.lean) | Give state updates for each candidate and a terminal predicate. | [Hamiltonian paths and cycles](../AlgorithmAnalysis/Graphs/Tours/Hamilton.lean) |
| [Finite domains](../AlgorithmAnalysis/Core/Constraints.lean) | Show that pruning preserves every restriction of an accepted total map. | [Coloring, cliques, embeddings and queens](../AlgorithmAnalysis/Graphs/Constraints/Exact.lean) |
| [Parametric search](../AlgorithmAnalysis/Core/Parametric.lean) | Prove the predicate monotone, the upper endpoint feasible and each decision call bounded. | [Minimum price range](../AlgorithmAnalysis/Profile/Optimization/Optimize.lean) |
| [Label setting](../AlgorithmAnalysis/Graphs/Rules/Setting.lean) | Edge actions preserve the order and never decrease a label. | [Consistent heuristics and bottlenecks](../AlgorithmAnalysis/Graphs/Paths/Heuristic.lean) |

### Budget a loop that removes jobs

Suppose a scheduler scans the unfinished jobs in index order. It removes the first one with no outstanding prerequisite and starts another scan. If a pass finds no such job, it stops. Is a budget of six source tests enough for four jobs?

```lean
import AlgorithmAnalysis.Graphs.Traversal.Elimination

open AlgorithmAnalysis AlgorithmAnalysis.Search

#eval Kahn.measured (fun _ : Fin 4 => [])
#eval Kahn.measured (Kahn.descending 4)
#guard (Kahn.measured (Kahn.descending 4)).cost == 10

example {n : ℕ} (a : Bucket.Row n) :
    (Kahn.measured a).cost ≤ n * (n+1) / 2 :=
  (Kahn.measured_spec a).1
```

With no dependencies each scan succeeds on its first test, for four tests in total. When each larger index points to every smaller one, only the last remaining job in index order can run. The scans cost $4+3+2+1=10$ tests. Six would be insufficient. [`Kahn.measured_sharp`](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean) proves attainment at every size. Each source test may inspect several adjacency lists.

To reuse [`Measured.eliminate_bound`](../AlgorithmAnalysis/Core/Eliminate.lean), choose a size for your state. Show that each pass costs at most that size and that a pass returning `some next` strictly decreases it. A pass returning `none` still pays for its tests. The [scheduler example](../examples/Elimination.lean) uses the pending list length to bound work from any intermediate state. The same rule bounds [core decomposition](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean) using the cardinality of the surviving set.

### Fill a table from a local rule

Suppose you know how to update a row but do not want to write a traversal or a separate cost induction. [`Measured.layers`](../AlgorithmAnalysis/Core/Tabulate.lean) takes an initial row indexed by `Fin w`, a step of the form `k → previous row → column → measured cell` and a layer count. The step sees the entire previous row. If it also needs entries to its left in the **current** row, consider the [suffix grid](../AlgorithmAnalysis/DynamicProgramming/Grid.lean) with an appropriate ordering of the dependencies.

1. Define `P j i x` to say what value `x` means at layer `j` and column `i`.
2. Prove `P 0 i (initial i)` at every column.
3. Assume the previous row satisfies `P` at every column. Prove that the step returns the intended value at layer `j+1` and incurs the specified charge.
4. Use `Measured.layers_uniform` for an exact charge of `c` per cell, giving `k * (w * c)` after `k` layers. For a varying upper bound, use `Measured.layers_spec`. For the actual sum of costs use `Measured.layers_cost`.

In the [runnable example](../examples/Layers.lean), `P j i x` says `x = Nat.choose j (i.val+1)`. The leading coefficient one is implicit. To compute a row prefix, apply [`row_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean). To get a single coefficient use `single_spec`. Here the cost is an equality, so it is possible to prove precisely how much work is saved.

### Use earlier entries to find an optimum

Suppose a customer needs a shipment of exact size `n`. You can reuse packages in a list of `(capacity, fee)` pairs. To try a package of capacity `w`, look up the cheapest way to fill the remaining `n-w`. Any earlier size might be needed, so keeping just the previous answer would lose information.

If that is your problem, you can specialize [`Cutting.solve`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean) directly. Use the first component as a natural width and the second as a signed price. A successful result has the minimum possible sum of fees. The theorem below proves a bound on that sum from **any** competing shipment, even if the optimum is unknown.

```lean
import AlgorithmAnalysis.DynamicProgramming.Cutting

open AlgorithmAnalysis.Cutting

example (packages : List (Nat × Int)) (n : Nat)
    (chosen other : List (Nat × Int))
    (found : (solve Prod.fst Prod.snd packages n).value = some chosen)
    (fits : Fits Prod.fst packages n other) :
    total Prod.snd chosen ≤ total Prod.snd other :=
  (solve_spec Prod.fst Prod.snd packages n).2.le found fits
```

The first part of `solve_spec` gives `n * packages.length` trials. The second part, `Minimize.Optimal`, supplies `.sound` to check the chosen shipment, `.le` to compare it with a competitor, and `.none_iff` to characterize failure. See [the worked example](../examples/README.md#find-an-optimum-and-count-the-trials) for concrete inputs.

For a different recurrence, reuse the rules that prove this result.

1. Give [`Measured.fill`](../AlgorithmAnalysis/Core/History.lean) a step at index `k`. It receives a vector of length `k`. A lookup needs a proof that the requested index is strictly smaller than `k`.
2. Define `P k x` to describe a valid answer. Under `Measured.Entries P prior`, prove that the step establishes `P` and costs `budget k`. Use `fill_exact` to get the sum of these charges and the invariant at every position. Use `fill_spec` for upper bounds.
3. If a step considers alternatives, let [`Minimize.run`](../AlgorithmAnalysis/Core/Minimize.lean) score each successful candidate. A trial also counts when a choice returns `none`. The theorem `run_spec` establishes optimality among the actual candidates.
4. Use `Optimal.transfer` to justify the restricted search. Show that its candidates are legal. Given any feasible solution, show how to construct a candidate with no larger score. For the shipment, keep its first package and replace the rest by the optimum already stored for the remaining size.

[Matrix chains](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean) use the same rules. One vector entry contains all answers for a fixed interval length. Keep the root split of a competing tree and replace both subtrees by their stored optima. This preserves dimensions and can only decrease the number of scalar multiplications.

## Compare possible runs with alternative budgets

Use [`Profile.Covered A B`](../AlgorithmAnalysis/Profile/Basic.lean) when **one** element of `B` must cover all coordinates of each outcome in `A`. Use `Joint.Ensures` instead when a single fixed budget suffices. Use [`Profile.sequence`](../AlgorithmAnalysis/Profile/Outcomes.lean) when later work depends on which result came back. It retains outcomes separately by result.

[`Budgets.lean`](../examples/Budgets.lean) checks a job requiring one read and one write against `(2,0)` and `(0,2)`. Neither limit is enough. `Blocks.test` computes the answer given an upper box for the left set and a list containing each active coordinate. If a finite-state service can repeat work, `Network.peak` computes either an attained maximum, unboundedness or the absence of a returning run. A loop counts toward unbounded work only if a successful exit can follow it.

See [the mathematical results](results.md#joint-costs-and-scalar-tests) for test families, price restrictions and finite-state certificates.

## Amortize repeated visits

[`Expansion.run`](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean) takes rows `V → List E`, an update `σ → V → E → σ`, a pending set, a state and a schedule. The caller chooses the edge payload and state. A request consumes one event. When the vertex is pending, the procedure erases it and charges one more event per row entry, including duplicates.

For a property `I p s`, prove it initially and after folding one pending row with `update`. `Expansion.run_spec` supplies agreement with the ordinary fold, the final invariant and the inequality

$$
C + \sum_{v\in P_{\rm end}} \lvert a(v)\rvert
\leq \sum_{v\in P_{\rm start}} \lvert a(v)\rvert + \lvert L\rvert .
$$

[`Expansion.pending_eq`](../AlgorithmAnalysis/Graphs/Rules/Expansion.lean) identifies the remaining set as the initial set minus the vertices requested by $L$. A second phase can spend this remaining potential. In [`Example.phase`](../scripts/Example.lean), requests `[0,0,2]` scan row zero once and leave row one pending.

For a different state machine, apply `Measured.amortized`. Prove that each measured step returns the ordinary next state, preserves the invariant and satisfies $c+\Phi(s')\le\Phi(s)+b(x)$. Induction gives the full fold's value and invariant with a total charge bounded by the initial potential plus the sum of the budgets less the final potential.

## Mix relaxation and queue costs

A `Closure.Input n` is a table of optional integer weights. `none` means no arc. [`Bounds.pass_exact`](../AlgorithmAnalysis/Graphs/Paths/Relaxation.lean) proves that an instrumented scan returns the ordinary row. Its exact cost is the sum of the outdegrees in the supplied order. Rows skipped cost nothing and repeated rows incur repeated costs. With a topological permutation, `dag_spec` gives exactly $M$ visits and the shortest-path postcondition.

```lean
import AlgorithmAnalysis.Graphs.Paths.Relaxation

open AlgorithmAnalysis AlgorithmAnalysis.Bounds

inductive Work | tick

example {n : ℕ} (g : Closure.Input n) (s : Fin n) :
    (pricedSigned Work 2 3 g s).Ensures (2 * (n * arcCount g) + 3 * (n + arcCount g))
      (fun d => Closure.Exact g d s) :=
  pricedSigned_spec Work 2 3 g s
```

This assigns two units to every attempted relaxation and three to every stack removal. `pricedSigned_exact` gives the actual charge in terms of the final improvements and the outgoing entries at vertices reached from them. `signed_spec` counts only relaxations. Neither counts the enumeration of matrix entries, the row comparison or result materialization.

## Use a real RAM instruction bound

To count instructions in your own program, start with [array copy](../examples/ArrayCopy.lean). Write the program in [`RAM.Model`](../AlgorithmAnalysis/RAM/Model.lean) and specify what the output memory must contain. Use [`Within.forLt`](../AlgorithmAnalysis/RAM/Loops.lean) to lift a local invariant and a per-iteration body budget $b$ to a budget of $(b+2)n+2$ steps. This includes loop control. [`Charges.within`](../AlgorithmAnalysis/RAM/Charges.lean) applies a price to the same computation when expression evaluation matters.

### Apply a graph scan

[`Bounds.Invariant`](../AlgorithmAnalysis/Graphs/Rules/Heap.lean) exposes the state of a [priority scan](../AlgorithmAnalysis/Graphs/PriorityScan/Model.lean). Choose a rule built from the source key, destination key, arc weight, constants and addition. Write an assertion `I X r p` on pending vertices, keys and parents.

1. Prove `init` for all initial parent arrays and keys agreeing with the seeds on valid indices.
2. Prove `step` for any pending maximizer and the ordered batch of outgoing offers. The batch states the effects on keys and parents independently of heap pointers.
3. Establish `Engine.Input G m` for the represented network and memory. Apply `Invariant.run` and derive the desired result from `I ∅ r p`. Use `Invariant.fine` if expressions and comparisons should carry the syntax-based fee.

[Seed propagation](../AlgorithmAnalysis/Graphs/Paths/Propagation.lean) is a worked client. Its rule `.src` offers the extracted key unchanged. A path witnesses each key and every settled arc has nondecreasing labels. At termination these facts identify the maximum reachable seed. The machine theorem includes heap maintenance. It assumes the linked adjacency representation. To include building it, compose a loader and its postcondition with `Bounds.sequence`.

The direct [Dijkstra](../AlgorithmAnalysis/Graphs/Paths/Dijkstra/Program.lean) and [Stoer–Wagner](../AlgorithmAnalysis/Graphs/Cuts/StoerWagner/Program.lean) programs start from flat arrays. See the [result guide](results.md) for their input hypotheses and numerical bounds.
