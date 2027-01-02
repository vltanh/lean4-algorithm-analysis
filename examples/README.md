# Worked examples

Use the examples from the repository root with [Elan](https://github.com/leanprover/elan) on your path. Fetch the compiled dependencies and build the library before the first run.

```bash
lake exe cache get
lake build AlgorithmAnalysis
lake env lean examples/Start.lean
```

Each file stands on its own. `#eval` prints a concrete result. `#guard` makes an unexpected answer or cost fail the check. A theorem takes arbitrary inputs and proves a statement about every one of them. When working in the Lean editor, put the cursor on a name to see its type and follow the definition to see exactly what the program charges.

## Choose a starting point

[Costs and proof rules](#costs-and-proof-rules) · [Graphs and trees](#graphs-and-trees) · [Ordering and intervals](#ordering-and-intervals) · [Strings and dynamic programs](#strings-and-dynamic-programs) · [Arithmetic and geometry](#arithmetic-and-geometry)

### Costs and proof rules

| Question | Example | What to change |
| --- | --- | --- |
| Which assumption changes the answer? | [Catalogue counterexamples](Catalogue.lean) | Follow a queue insertion, delete a tied tree edge or correlate the random choices in a sampler. |
| Can I use a verified operation in another proof? | [Insertion sort](Start.lean) | Replace the input lists. Try ties or an empty list. |
| What does early return save? | [Linear search](EarlyExit.lean) | Move the key or remove it. The theorem expresses the exact cost using its first position. |
| How sensitive is my algorithm to the price of copying? | [Filtering](TwoCosts.lean) | Change the predicate or the price of a retained item. |
| Does a loop budget cover the final test? | [RAM array copy](ArrayCopy.lean) | Compare the body cost with the full instruction budget and the expression bill. |
| Can a traversal avoid copying part of a list? | [Linked lists](LinkedList.lean) | Compare append, reverse and a fused traversal. |
| What can I prove using just the cost theorems? | [Arrays, heaps, packing and selection](Advanced.lean) | Try an append across a capacity boundary or compare heaps of equal size. |
| Will a run fit an offered resource plan? | [Budgets and retries](Budgets.lean) | Change an offered budget or the charge on a loop. |

### Graphs and trees

| Question | Example | What to change |
| --- | --- | --- |
| What happens if there are parallel arcs? | [Graph queries](Reachability.lean) | Remove an occurrence of `(0,1)` or reverse an arc. |
| Which vertices must every route visit? | [Components and dominators](Components.lean) | Add a return arc. Check the component labels and the vertices that every route from the source must visit. |
| Can a repeated successor step reach the target? | [Functional graphs](Travel.lean) | Start on a cycle or on a branch leading to it. Reverse the query. |
| Can the cheapest routes have different lengths? | [Fares, ties and tickets](FlightRoutes.lean) | Repeat a departure. Compare the route count, hop range and list of cheapest fares. |
| What is the least tree cost strictly above the minimum? | [Spanning trees and arborescences](SpanningTrees.lean) | Make the undirected trees tie or move the root of the directed graph. |
| When do the endpoints become connected? | [Temporary roads and potential differences](DisjointQueries.lean) | Shorten a road lifetime or impose a conflicting difference. |
| Can a shipment meet its constraints? | [Minimum cost flow and circulation](FlowBalances.lean) | Increase the delivery amount or change a lower bound. |
| Which objects occur exactly once? | [Maximal cliques and de Bruijn words](Enumerations.lean) | Connect the isolated vertex to a triangle vertex or change the alphabet size. |
| How many candidates must a scheduler test? | [Topological scheduling](Elimination.lean) | Change the dependency rows. Compare a blocked schedule, free choices and the worst case. |
| Which prerequisites force a task? | [Forward chaining](Prerequisites.lean) | Supply a draft to start a cycle, then forbid the resulting report. |
| Can a longest path avoid the root? | [Tree paths](TreePaths.lean) | Move a branch or extend a chain. Compare the node visits with and without repeated height scans. |
| Which requests use a particular vertex? | [Preorder, subtrees and path counts](TreeQueries.lean) | Ask for a path from a vertex to itself. Compare its subtree and path contributions. |
| How often can the same color move? | [Overlapping color sets](ColorTransfers.lean) | Set the minimum gap in set sizes to zero to allow ties, or to one to require a strictly larger destination. |
| Where should a tree query split? | [Heavy chains, centroids and merge times](TreeHierarchy.lean) | Change the endpoint, the requested distance or the order of road arrivals. |

### Ordering and intervals

| Question | Example | What to change |
| --- | --- | --- |
| When should I sort before searching? | [Batch frequencies](Preprocessing.lean) | Vary the number of requests and the order of the data. |
| Is a range index worthwhile? | [Maximum subarray](Intervals.lean) | Correct a daily change or switch between empty and nonempty segments. |
| Which range index fits my updates? | [Inventory](RangeSums.lean) | Change a delivery, then apply overlapping credits. |
| How can I update a rectangle? | [Grids and Fenwick trees](GridQueries.lean) | Compare an empty rectangle with a nonempty one, then change a cell. |
| Do I need point changes, reversals or range caps? | [Blocks, implicit treaps and segment tree beats](RangeEdits.lean) | Move a boundary off a block edge or impose a cap equal to the second largest key. |
| What does a rank mean when keys repeat? | [Ticket sales, medians and range selection](RankQueries.lean) | Use the same bid twice. Check the lower median of a window of even width. |
| How far must the endpoints move? | [Window order and saved roots](OfflineQueries.lean) | Change the block width or query an earlier prefix. |
| How do I count distinct keys in a batch? | [Buckets and moving windows](DistinctCounts.lean) | Repeat an interval and compare the order of the answers. |
| When was the last strictly higher price? | [Windows and spans](Windows.lean) | Repeat the last price or vary the window width. |
| Which interval maximizes my objective? | [Distinct runs, histogram area and bounded sums](WindowOptima.lean) | Repeat a label, flatten a peak or change the permitted lengths. |
| How does a sum retain multiplicity? | [Prefixes, pairs and subset sums](SumQueries.lean) | Insert a zero. Compare the list of distinct sums with their weights. |
| Do I need the length or the actual increasing sequence? | [Heights](Increasing.lean) | Lower a late value and inspect the minimal tails. |
| Which items can share a pile or a machine? | [Decreasing piles and compatible jobs](GreedyChains.lean) | Repeat a height or reduce the number of machines. Check the resulting partition. |
| Does the surviving candidate really have a majority? | [Counting ballots](Majority.lean) | Compare different votes that leave the same candidate and balance. |

### Strings and dynamic programs

| Question | Example | What to change |
| --- | --- | --- |
| How do prefixes and ties behave? | [String sorting, dictionaries and text search](TextSearch.lean) | Reorder the page numbers, remove a prefix or include a multibyte symbol. |
| May the match skip a symbol? | [String tables](Strings.lean) | Insert a letter in the middle of the longer word. |
| Which words satisfy a constraint? | [Digit tables, pattern automata and compositions](Counting.lean) | Change the base, the pattern or an individual capacity. |
| Do I need to accept every booking? | [Schedules](Schedules.lean) | Vary a finish time or a dependency. |
| Do I need the whole table? | [Pascal’s triangle](Layers.lean) | Change the row and column. Compare the cost of computing a row prefix with the cost of a single entry. |
| Can I split the last item? | [Boxes and bulk goods](Knapsack.lean) | Compare whole boxes with a fractional packing and check the value certified by the marginal price. |
| How much work goes into finding an optimum? | [Planning](Planning.lean) | Change the denominations, use fees instead of revenue or vary a matrix dimension. |
| What information does a bit mask encode? | [Matchings, visits, rides and tilings](SubsetTables.lean) | Remove a legal pairing or change the width of a board. |
| Which candidate splits must be tested? | [Row minima, partition and merging](MonotoneTables.lean) | Make two costs equal and follow the chosen split. |
| When does a line give the best value? | [Li Chao trees and monotone hulls](Envelopes.lean) | Try parallel lines or change the jump fee. |
| How long does a random process take? | [Uniform plate draws](CompletionTime.lean) | Keep the number of pieces fixed and redistribute them among the plates. |
| Does a player have to lose? | [Nim, acyclic labels and draws](Games.lean) | Remove the self-loop and check which moves still avoid a loss. |

### Arithmetic and geometry

| Question | Example | What to change |
| --- | --- | --- |
| Can a larger exponent need less work? | [Arithmetic](Arithmetic.lean) | Compare a power of two with its predecessor. |
| Which positions have coprime values? | [Sieves, divisor sums and rotations](Divisibility.lean) | Repeat a value or introduce a shared prime factor. |
| What does one mask contribute? | [Submasks, Gray order and transforms](BitTables.lean) | Compare ordinary counts with a subset transform. |
| Can I choose any subset or only a segment? | [Binary bases and tries](XorQueries.lean) | Insert a dependent word and compare rank and maximum XOR. |
| Which variables are free? | [Elimination, powers and determinants](LinearSystems.lean) | Change a free coordinate, check the resulting solution or vary a graph weight. |
| When is a short prefix enough to predict a term? | [Learning a linear recurrence](Recurrences.lean) | Alter the final sample and inspect the learned order. |
| Which coefficients wrap around? | [Products over a finite field](ResidueTransform.lean) | Compare cyclic convolution with a zero-padded product. |
| What does reversing the vertices change? | [Distance and signed area](Plane.lean) | Reverse the triangle and compare its determinant sum. |
| Is a point on the boundary? | [Lattice counts and ray crossings](LatticePoints.lean) | Query a vertex, an internal diagonal or an exterior point. |
| Which pair realizes the diameter? | [Convex chains and rotating calipers](HullQueries.lean) | Add a collinear site or repeat an endpoint. |
| How should coincident events be ordered? | [Rectangle area and segment intersections](PlaneSweep.lean) | Make two sides coincide or reduce a segment to a point. |

The sample guards pin down the printed cases. Add a fresh `#eval` to experiment without changing those assertions.

## Read a result and its proof

[`Start.lean`](Start.lean) sorts lists in opposite orders.

```text
{ value := [1, 2, 3, 4], cost := 3 }
{ value := [1, 2, 3, 4], cost := 6 }
```

Insertion sort puts the head into a sorted tail. The head of a strictly increasing list always fits at the front. In the reverse order it must pass every element of the tail. Both inputs have the same length, so their worst-case budget is the same.

The proof `insertion_spec xs` has two useful projections. Take `.1` for the comparison bound and `.2` for the result property. The latter proves both that no entry was lost or duplicated and that keys are in order. Inspect [the source](../AlgorithmAnalysis/Sequences/Ordering.lean) to see the comparison being charged.

## Decide whether to preprocess

```bash
lake env lean examples/Preprocessing.lean
```

Suppose you need the number of occurrences of each requested key, including duplicate requests. [`Preprocessing.lean`](Preprocessing.lean) compares a full scan per key with mergesort followed by binary searches for the equal ranges.

| Requests on the example list | Scan comparisons | Sort and search comparisons | Selected cost |
| --- | --- | --- | --- |
| `[0]` | 64 | 293 | 64 |
| `[0, 1, 5, 8, 11, 0, 9]` | 448 | 368 | 368 |

On every input with 64 entries, sorting needs at most $64\cdot6+1-2^6=321$ comparisons. Locating both ends of a range needs at most $2\lceil\log_2 65\rceil=14$ more. For seven requests the bound is $321+7\cdot14=419$, strictly below the 448 comparisons that scanning must make. This conclusion holds for every arrangement of the data. The example prints actual counts, which can be lower.

[`Frequency.adaptive`](../AlgorithmAnalysis/Sequences/Frequency.lean) uses these upper bounds to choose a branch before running it. Only that branch runs. The bound excludes making a vector, reading list lengths and computing the budgets. In particular it does not promise to choose the fastest branch on each input.

## Reuse a representation

```bash
lake env lean examples/Reachability.lean
```

The [road network](Reachability.lean) has vertices `0,1,2,3` and arcs `[(0,1), (0,1), (1,2)]`. A path of length zero is allowed in a reachability query.

| Request | Answer | Stack pops | Reason |
| --- | --- | --- | --- |
| `0 → 2` | `true` | 4 | Pop the starting vertex, both entries for vertex 1 and the entry for vertex 2. |
| `2 → 0` | `false` | 1 | Vertex 2 has no outgoing arcs. |
| `3 → 3` | `true` | 1 | A vertex reaches itself without traversing an edge. |

`EdgeList.reachable` measures the search in stack pops. `EdgeList.batch` constructs the rows once and accounts for setup and all queries separately. Here it reports three insertions and six pops. With the same queries and only one arc from 0 to 1 the answers agree, but setup costs two insertions and the batch uses five pops. To recover an actual path, pass `EdgeList.rows roads` to `Routes.shortest`. It returns `some [0, 1, 2]` from 0 to 2 and `none` in reverse.

For a component query, add the return arc `(2,1)`. The graph has $M=4$ stored arcs but $D=3$ distinct directed pairs. [Tarjan](../AlgorithmAnalysis/Advanced/Tarjan.lean) charges $3n+M=16$ outer tests, stack events and arc scans. [Kosaraju](../AlgorithmAnalysis/Graphs/Traversal/Postorder.lean) charges $4n+M+D=23$ DFS requests because the transpose groups repeated arcs. Building that transpose is separate. The theorem `Delivery.agree` compares pairs of labels within each result, so the algorithms may choose different representatives.

### Price a route with parallel departures

In [FlightRoutes.lean](FlightRoutes.lean) the direct flight from 0 to 3 costs 7. The route via 2 has the same price. Either copy of the flight from 0 to 1 starts another route of price 7, via 1 and 2. Counting by vertex sequence would merge those last departures. The shortest-route table counts four itineraries and gives a hop range of 1 to 3.

Allowing repeated visits gives a different question. Each pass around the loop at 1 adds 3 to the fare. The first seven fares in order are `[7,7,7,7,10,10,13]`. If the traveler must spend a half-price ticket, taking the direct flight costs 3 after rounding down. The empty walk from 0 to itself cannot use a ticket, and no flight returns to 0.

## Schedule jobs with prerequisites

```bash
lake env lean examples/Elimination.lean
lake env lean examples/Prerequisites.lean
```

In the [workshop](Elimination.lean), jobs 0 and 2 are available immediately. Job 0 releases job 1, even though the input repeats that dependency. Job 3 depends on itself and blocks job 4.

| Scheduler | Jobs in order | Measured work |
| --- | --- | --- |
| [Repeated source tests](../AlgorithmAnalysis/Graphs/Traversal/Elimination.lean) | `[0,1,2]` | 5 source tests. A test may scan several adjacency lists. |
| [Indegree queue](../AlgorithmAnalysis/Advanced/Indegree.lean) | `[0,2,1]` | 22 indexed counter operations and FIFO events. Job 2 was already waiting when job 1 became ready. |

The queue budget on this input is $4n+2M=28$. Each blocked job saves a push and a pop, and the blocked rows save a decrement per entry. The resulting charge is $28-4-2=22$. The theorem `Schedule.same_jobs` proves that the orders agree up to permutation on every input.

Use [Horn rules](Prerequisites.lean) when a task has several ways to become available or a combination of facts is forbidden. A draft enables a review and a review enables a draft. Neither follows from the cycle alone. Supplying a draft unlocks the report. A rule forbidding that report then makes the system inconsistent.

## Instrument your code

```bash
lake env lean examples/EarlyExit.lean
lake env lean examples/TwoCosts.lean
```

In [`EarlyExit.lean`](EarlyExit.lean), the operation `Measured.tick Comparison (key == x)` returns the result of the equality test and adds one unit. Lean's `do` notation sequences the charges on the branch taken. Returning from the empty list costs zero tests. A hit at the front takes one. A miss pays one plus the cost on the tail. This is the induction behind `contains_spec`.

| Search for 7 in | Answer | Tests |
| --- | --- | --- |
| `[7, 2, 7, 3]` | `true` | 1 |
| `[2, 3, 7, 5]` | `true` | 3 |
| `[2, 3, 5, 8]` | `false` | 4 |

`many_spec` uses the single-query proof as an input to `Measured.batch_spec`. The bound for a batch of $q$ requests on $n$ entries is $qn$. `linear` shows how to state the single-query bound in Mathlib's asymptotic notation.

In [`TwoCosts.lean`](TwoCosts.lean), filtering `[12, 4, 15, 8]` at threshold 10 yields `[12, 15]`. `Joint.tick` records four predicate tests and two output copies. At prices 1 and 5 the total is $4+10=14$. At prices 2 and 1 it is $8+2=10$. The proof `exact_cost` quantifies over all prices. Inspecting the separate counters also explains which part of a computation an optimization would have to reduce.

## Count the instructions of a loop

[ArrayCopy.lean](ArrayCopy.lean) uses `AlgorithmAnalysis.RAM.Loops` and `AlgorithmAnalysis.RAM.Charges`. Its program copies the first $n$ entries of `src` into `dst`. After $j$ iterations the first $j$ entries agree with the source. The rest of the destination keeps its initial contents. The statement covers any initial arrays, including an empty prefix.

`Within.forLt` charges initialization, every guard, the body and the index increments. With one array assignment per body, the budget is $3n+2$. Even at $n=0$ the program initializes the index and tests the guard. `copy_bill` charges the subexpressions in each instruction too. The largest charge is four, so $4(3n+2)$ suffices for the same output guarantee.

```bash
lake env lean examples/ArrayCopy.lean
```

## Query a changing sequence

```bash
lake env lean examples/Intervals.lean
```

For daily net changes `[-5,4,-3,6,-8,5]`, the best contiguous gain is 7, from `[4,-3,6]`. [`kadane`](../AlgorithmAnalysis/Sequences/MaxSegment.lean) allows the empty segment, so an entirely negative series gives zero. If a trading period must include a day, use `nonempty`. It returns `some (-1)` on `[-5,-4,-1]` and `none` on an empty list.

| Operation on the sample | Best gain | Comparisons of sums |
| --- | --- | --- |
| Scan the whole list | 7 | 12 |
| Build the index | Stored in the tree | 34 |
| Query the original interval `[0,6)` | 7 | 8 |
| Replace the entry at index 2 by 2 | Stored in the tree | 13 |
| Query `[0,6)` after the correction | 12 | 8 |
| Query `[2,5)` after the correction | 8 | 16 |

Here a scan is cheaper for a single request. The shorter interval crosses a boundary and takes more work in the tree than the full query. For longer inputs the index guarantees a logarithmic comparison bound for every query or update after construction. In [`revise_spec`](Intervals.lean), the update proof supplies the input invariant for the query proof through `Measured.Ensures.bind`.

## Avoid copying a reversed list

```bash
lake env lean examples/LinkedList.lean
```

A stack stores pending records in reverse order. Reversing `[4,3,2,1]` by appending singletons builds 10 cells. An accumulator uses 4. If the next step appends `[5,6]`, start the accumulator at `[5,6]`. The [`fuse` proof](LinkedList.lean) shows exactly how many copies this saves for any pair of lists. The middle and end queries count tail advances instead of cell constructions.

## Choose a range query

```bash
lake env lean examples/RangeSums.lean
lake env lean examples/Windows.lean
```

For signed deliveries `#[5, -2, 7, -1, 3]`, the sum over `[1,4)` is 4. A prefix table subtracts the totals at the endpoints. The Fenwick tree reads as many cells as there are set bits in the endpoints. Both read twice here. Try `[3,5)`, where the Fenwick tree reads four cells. [`agree`](RangeSums.lean) proves equality of the answers on every valid interval.

* For fixed data, reuse the prefix table. Its query always reads twice.
* For point corrections, use `Fenwick.add`. The delivery at index 2 falls by 3, so the sum falls to 1. The proof `corrected_sum` passes the updated tree invariant into the query theorem.
* For batches of interval credits, mark the endpoints and recover daily totals at the end. To ask for one day's credit between updates, store the differences in a Fenwick tree.

For prices, ask whether the window width is fixed. [`Windows.maxima`](Windows.lean) emits a result only after a full window. A stock span includes today and runs back to the day after the last strictly higher price, or to the start. On the final equal prices `85, 85` the rolling high stays at 85 while the span grows from 6 to 7. The concatenation example shows how to apply the same window rule when order matters.

The same [example](Windows.lean) compares a [monotone deque](../AlgorithmAnalysis/Sequences/MonotoneWindow.lean) with the aggregate queue on `[100,80,60,70,60,75,85,85]` at width 3. Each reports `[100,80,70,75,85,85]`. The queue uses 20 calls to the lifted maximum operation. The deque uses 9 key comparisons and copies one entry during compaction. A call with an empty aggregate can avoid comparing any keys, so the counters measure different work.

To test the maximum comparison count, take `[0,1,1,0,1,1,0,1]` and width 4. Each arrival after a zero takes one comparison. Other arrivals after the first take two. The total is 11, exactly `MonotoneWindow.limit 4 8`. The proof applies to all lengths and widths.

For many arbitrary queries on fixed prices, [`SparseTable.build`](../AlgorithmAnalysis/DataStructures/SparseTable.lean) stores blocks of power-of-two lengths. The example uses 13 combinations and stores 21 cells. Querying `[2,5)` combines `[2,4)` and `[3,5)`. Their shared price is harmless because `max x x = x`. Indexing this way for ordinary sums would add the shared price twice. [`same_windows`](Windows.lean) proves agreement with the window scan for every associative, idempotent operation and every full window.

## Order a batch of intervals

[OfflineQueries.lean](OfflineQueries.lean) compares moving a window with saving a prefix index. Start with an empty window at the origin. On 32 positions request every combination of a left endpoint in $\lbrace 0,4,8,12\rbrace$ and a right endpoint in $\lbrace 16,20,24,28\rbrace$. Reaching the first interval costs at least 16 endpoint moves. Reaching any different interval costs at least four more. A zigzag order attains the lower bound $16+15\cdot 4=76$, even among walks allowed to repeat visits.

The [grid proof](../AlgorithmAnalysis/Sequences/MoGrid.lean) generalizes the [OI Wiki example](https://oi-wiki.org/misc/mo-algo/). For distinct counts, [saved Fenwick roots](../AlgorithmAnalysis/DataStructures/Distinct.lean) let you answer the same requests in arrival order. Compare the cost units in the [companion](../docs/paper/supporting_results.pdf). The window charges movement and the index charges cell accesses.

In [DistinctCounts.lean](DistinctCounts.lean), consider the labels `[1,2,1,3,1]`. The queries ending at 4 have left endpoints 1, 2 and 1. A sweep keeps a marker at the latest occurrence of each key. At this endpoint it has markers at positions 1, 2 and 3, so the answers in the bucket are `[3,2,3]`. The entire batch needs five Fenwick reads. [Mo’s algorithm](../AlgorithmAnalysis/Sequences/MoDistinct.lean) instead places the repeated requests side by side. The second copy needs no movement. Going from `[0,1)` to `[4,5)` moves each endpoint four places, in addition to the first step out of the empty window.

## Select a rank when keys repeat

In [RankQueries.lean](RankQueries.lean), positions `[1,5)` of `[4,0,5,0,7,3]` contain `[0,5,0,7]`. Sorting this slice gives `[0,0,5,7]`. Rank 2 is 5 because both copies of 0 precede it. Ranks start at zero.

| Index on keys below 8 | Construction on the full list | How to find the number of keys below 4 in the slice |
| --- | --- | --- |
| [Wavelet tree](../AlgorithmAnalysis/DataStructures/Wavelet.lean) | 18 threshold comparisons | Subtract the left-branch ranks stored at the endpoints. |
| [Persistent frequencies](../AlgorithmAnalysis/DataStructures/FrequencyVersions.lean) | 24 nodes built | Subtract the left-child sizes of the corresponding prefix roots. |

Both counts are 2. Follow the right branch, requesting its smallest key. Each index takes three branch decisions in total. The proof `same_rank` uses a shared [specification](../AlgorithmAnalysis/DataStructures/RangeRank.lean) to show the answers coincide for every valid query.

## Recover an increasing subsequence

```bash
lake env lean examples/Increasing.lean
```

For `[3,4,5,1,1]` the smallest attainable last keys for increasing lengths are `[1,4,5]`. No 1 occurs before the 4. The [reconstruction](Increasing.lean) follows saved predecessors and returns `[3,4,5]`. Both versions use 7 comparisons. Use `Subsequence.lis` for the length and `Increasing.recover` when a caller needs an actual witness.

## Choose a string specification

```bash
lake env lean examples/TextSearch.lean
lake env lean examples/Strings.lean
```

With `car` and `cart` in a [trie](TextSearch.lean), an exact lookup for `carton` fails. A longest-prefix query selects `cart`, or `car` if `cart` is erased. For a match anywhere in a text, `naive` and `boyerMoore` return the same first offset. Searching for `cat` in `hello world` takes 9 and 3 comparisons respectively. Building the bad-character table separately costs 259 writes for the byte alphabet. A match in `πcat` starts at byte 2.

To report overlapping matches, search for `aba` in `ababa`. Z returns starts `[0,2]` and KMP returns exclusive ends `[3,5]`. The [conversion theorem](../AlgorithmAnalysis/Sequences/ZAlgorithm.lean) adds the pattern length to a start. The same Z table for `ababa` identifies the periods `[2,4,5]`. A period need not divide the word length.

When a common block must be contiguous, `ABCD` and `ABxCD` can share `AB` or `CD`. Permitting gaps recovers `ABCD`. Both [tables](Strings.lean) evaluate 20 interior cells. Their combination rules differ. The palindrome example uses one interval table to compute witnesses for both insertion and deletion.

A substring index answers a different question. In [TextSearch.lean](TextSearch.lean), the suffixes at offsets 0 and 2 of `[1,2,1,2]` share their first two symbols. Compare a one-symbol slice at 0 with a two-symbol slice at 2. The longer suffix starts at 0, but its shorter slice comes first. The rank order alone would give the wrong answer. The range minimum supplies the missing prefix length.

[Strings.lean](Strings.lean) compares palindromes by center, by distinct word and by query interval. Append a symbol to a palindromic tree to see whether it creates a node. Change a digit in a range index to test a palindrome without rescanning the interval. The product count measures exact integer operations, whose bit cost depends on the length of the word.

## Choose a scheduling objective

```bash
lake env lean examples/Schedules.lean
```

For a single room, supply bookings in finish order and select a largest compatible sublist. To accept every request, `Rooms.schedule` sorts by start time and assigns rooms. Bookings that touch at an endpoint are compatible. The [proof](Schedules.lean) uses simultaneous occupancy at time 3 to show why a single room cannot suffice.

When jobs have durations and prerequisites, give each job a list of earlier jobs. The earliest finishes are `[2,6,5,8]` when independent jobs can run concurrently. The project takes 8 time units. Evaluating the schedule and finding its maximum costs 12 visits, including the incoming dependencies. The proof `too_soon` excludes every feasible timetable with deadline 7.

If the number of machines is fixed, [GreedyChains.lean](GreedyChains.lean) maximizes the number of accepted bookings. Once `[0,2)` and `[0,4)` are booked, either machine can take `[4,5)`. Assign it to the one that finishes at 4. This leaves the other free at 2, so `[2,6)` fits. The example checks the resulting lists of jobs on each machine.

## Interpret an operation count

```bash
lake env lean examples/Arithmetic.lean
```

The binary expansions `1111` and `10000` represent 15 and 16. Repeated squaring starts at the leading set bit. For 15 each subsequent digit takes a square and a multiplication, giving 6 products. For 16 the trailing zeros take only 4 squares. [`squarings`](Arithmetic.lean) proves the general case.

At index 10, iterative Fibonacci uses 9 additions and fast doubling uses 9 products. The equal totals have different meanings. The example takes the answer 55 into Euclid’s algorithm. With inputs 89 and 55, the algorithm takes 9 remainder operations. [`smaller`](Arithmetic.lean) proves that every smaller second input requires fewer divisions, whatever the first input.

## Prove a table recurrence

```bash
lake env lean examples/Layers.lean
```

Suppose you need $\binom{10}{4}$. Pascal's rule adds two entries from the previous row. The left boundary has value one. Keeping the first four positive columns through row ten gives `[10,45,120,210]` and uses 40 additions.

If only the last coefficient matters, represent an entry by the number of choices made and the number skipped. The entry at $(a,b)$ is $\binom{a+b}{a}$. Its neighbors $(a-1,b)$ and $(a,b-1)$ suffice and the boundaries equal one. Only $4\cdot6=24$ additions are needed. Compare the calls `byRows 10 4` and `single 10 4`. The count ignores storing the rows and the bit size of the coefficients.

In [`Layers.lean`](Layers.lean), `cell` states what a single entry means. `all_columns` passes the base case and [`advance_spec`](../AlgorithmAnalysis/DynamicProgramming/Pascal.lean) to [`Measured.layers_uniform`](../AlgorithmAnalysis/Core/Tabulate.lean). The rule supplies the induction and the exact count. `cheaper` uses the resulting savings formula for every interior coefficient.

## Find an optimum and count the trials

```bash
lake env lean examples/Planning.lean
```

Suppose you need to make 6 using coins of value 1, 3 and 4. Starting with the largest coin leaves 2 to make with ones. [`change`](../AlgorithmAnalysis/DynamicProgramming/Cutting.lean) finds `[3,3]`. It tries every denomination at each target from 1 through 6, so its charge is 18 trials. With `[0,4,6]` and target 5 it returns `none`. A zero denomination is tried but cannot be used.

[`Planning.lean`](Planning.lean) shows how to use the result in your own proof. Give `at_most` the equation for a successful run and a feasible list of coins. It proves that your list is at least as long as the answer. For a failed run `impossible` rules out every feasible list.

The same price list can describe two different decisions. For `[(1,1),(2,5),(3,8),(4,9)]`, require total length 4 and permit reuse.

| Interpretation of a pair | Objective | Selected lengths | Value | Trials |
| --- | --- | --- | --- | --- |
| Length and selling price | Maximize revenue with `rod` | `[2,2]` | 10 | 16 |
| Capacity and shipping fee | Minimize fees with `shipping` | `[1,1,1,1]` | 4 | 16 |

For [matrix chains](../AlgorithmAnalysis/DynamicProgramming/MatrixChain.lean), `[10,100,5,50]` describes matrices $A,B,C$ with adjacent dimensions. The left grouping $(AB)C$ costs $10\cdot100\cdot5+10\cdot5\cdot50=7500$ scalar multiplications. The right grouping $A(BC)$ costs $75000$. The result stores the better tree and 7500 in `.value`. Its `.cost` is 4 because each adjacent pair has a single split and the whole chain has two. The planner never multiplies matrices.

### Restrict the candidate splits

In [MonotoneTables.lean](MonotoneTables.lean) split `[1,2,3,4]` into nonempty consecutive blocks. Minimize the sum of the squared block totals. With two blocks the best cut gives $6^2+4^2=52$. With three blocks the best cuts give $3^2+3^2+4^2=34$. Asking for more blocks than entries returns `none`, even if all the entries are zero.

The [partition proof](../AlgorithmAnalysis/DynamicProgramming/SquarePartition.lean) uses nonnegativity to order the leftmost optimal cuts as the prefix grows. Solving the middle row restricts the columns searched on either side. For [optimal search trees](../AlgorithmAnalysis/Advanced/Knuth.lean), two shorter intervals bound each root search. With three unit weights the best root is the middle key. The total search cost is 5 comparisons and finding the optimum takes 9 root trials.

## Distinguish table size from waiting time

In [CompletionTime.lean](CompletionTime.lean) each draw chooses a plate uniformly, including empty plates. Start with one piece on each of three plates. The first draw always succeeds. Once two plates are occupied the next success takes $3/2$ draws on average. The last piece takes another 3, giving $11/2$ in total. Put all the food on one plate and each success takes 3 draws on average, for a total of 9.

In either case the table has 20 cells, one per possible triple of counts of plates with one, two or three pieces. [`Plates.mean`](../AlgorithmAnalysis/Advanced/PlateExpectation.lean) connects its rational answer to the infinite sum of finishing times weighted by their probabilities.

## Check alternative budgets

```bash
lake env lean examples/Budgets.lean
```

Suppose a storage plan allows either two reads and no writes or two writes and no reads. A job with one of each fails both plans. Summing the limits or taking independent maxima would accept it. [`Budgets.lean`](Budgets.lean) uses `Blocks.test` and its correctness theorem to prove rejection. Offering `(1,2)` as an additional plan makes the job feasible.

A retry loop gives a different reason to keep the counters separate. State 0 can retry at a cost of one read or exit with one write. Every successful run has exactly one write. There is no finite upper bound on reads. State 2 can only loop, so no run from it reaches the exit. `Network.peak` distinguishes all of these outcomes.

## Apply the pattern elsewhere

The [library guide](../docs/analysis.md) covers local Lake dependencies, exact budgets, composition, asymptotic bounds and proof obligations. The [algorithm catalog](../docs/algorithms.md) links each implementation to theorems that a client can apply. The [verification guide](../docs/verification.md) explains what the automated checks establish.
