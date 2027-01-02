# Competitive programming coverage

This checklist tracks 106 projects from the competitive programming roadmap. The broader [algorithm catalog](algorithms.md) counts implementations, queries and analyses separately. Some projects span several entries. Other additions, such as the bit-counting algorithm, are outside these 106 projects.

**Covered** means the stated algorithm and its cost have Lean proofs for the scope in the row. **Partial** identifies the missing part of a project. **Open** means this expansion has yet to supply the requested proof. Related work may already exist under a different specification. The [cost table](complexity.md) specifies the operations counted. [Contest examples](../examples/Contest.lean) check concrete inputs. The [differential tests](../scripts/tests/Contest.lean) compare implementations with direct computations on small instances. Practice links illustrate a technique and may require additional problem-specific work.

| Area | Covered | Partial | Open |
| --- | ---: | ---: | ---: |
| Arrays and greedy algorithms | 5 | 2 | 7 |
| Range queries and ordered data | 6 | 4 | 5 |
| Trees | 0 | 3 | 9 |
| Graph algorithms | 1 | 1 | 13 |
| Dynamic programming | 5 | 1 | 8 |
| Strings | 1 | 1 | 6 |
| Number theory and counting | 4 | 1 | 5 |
| Linear algebra and bit operations | 2 | 0 | 7 |
| Games and geometry | 2 | 1 | 6 |
| **Total** | **26** | **14** | **66** |

## Arrays and greedy algorithms

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 1 | Coordinate compression | Covered | [Coordinates](../AlgorithmAnalysis/Sequences/Coordinates.lean) · Ranks, duplicates, order equivalence and comparisons | [USACO Guide · Silver](https://usaco.guide/silver/sorting-custom) |
| 2 | Greedy two-pointer pairing | Covered | [Gondola](../AlgorithmAnalysis/Sequences/Gondola.lean) · Feasible packing, threshold lower bound, optimality and exactly n cursor moves | [CSES · Ferris Wheel](https://cses.fi/problemset/task/1090) |
| 3 | Predecessor with deletion | Open |  | [CSES · Concert Tickets](https://cses.fi/problemset/task/1091) |
| 4 | Interval sweep | Covered | [Attendance](../AlgorithmAnalysis/DynamicProgramming/Attendance.lean) · Peak occupancy, half-open ties, optimal room count and sharp merge cost | [CSES · Restaurant Customers](https://cses.fi/problemset/task/1619) |
| 5 | Smallest missing subset sum | Covered | [SubsetSum](../AlgorithmAnalysis/Sequences/SubsetSum.lean) · First gap for nonnegative inputs after sorting | [CSES · Missing Coin Sum](https://cses.fi/problemset/task/2183) |
| 6 | Variable sliding window | Open |  | [CSES · Playlist](https://cses.fi/problemset/task/1141) |
| 7 | Prefix-frequency counting | Partial | [Prefixes](../AlgorithmAnalysis/Sequences/Prefixes.lean) · Signed targets and logical dictionary count. A concrete map and the two-pointer comparison remain. | [CSES · Subarray Sums II](https://cses.fi/problemset/task/1661) |
| 8 | Binary search with a greedy feasibility test | Covered | [Capacity](../AlgorithmAnalysis/Sequences/Capacity.lean) · Optimality for at most k blocks and for exactly k when feasible | [CSES · Array Division](https://cses.fi/problemset/task/1085) |
| 9 | Patience sorting and chain covers | Open |  | [CSES · Towers](https://cses.fi/problemset/task/1073) |
| 10 | Four-sum by pair tables | Open |  | [CSES · Sum of Four Values](https://cses.fi/problemset/task/1642) |
| 11 | Meet-in-the-middle subset sum | Partial | [SubsetSum](../AlgorithmAnalysis/Sequences/SubsetSum.lean) · Signed counting with multiplicities by sorting and binary search. Linear merging of half sums remains. | [CSES · Meet in the Middle](https://cses.fi/problemset/task/1628) |
| 12 | Largest histogram rectangle | Open |  | [CSES · Advertisement](https://cses.fi/problemset/task/1142) |
| 13 | Length-bounded maximum subarray | Open |  | [CSES · Maximum Subarray Sum II](https://cses.fi/problemset/task/1644) |
| 14 | Interval scheduling on k machines | Open |  | [CSES · Movie Festival II](https://cses.fi/problemset/task/1632) |

## Range queries and ordered data

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 15 | Two-dimensional prefix sums | Covered | [Rectangle](../AlgorithmAnalysis/DataStructures/Rectangle.lean) · Construction, queries and difference updates | [CSES · Forest Queries](https://cses.fi/problemset/task/1652) |
| 16 | Two-dimensional Fenwick tree | Covered | [FenwickGrid](../AlgorithmAnalysis/DataStructures/FenwickGrid.lean) · Signed point changes and rectangle sums. A toggle uses the change between old and new values. | [CSES · Forest Queries II](https://cses.fi/problemset/task/1739) |
| 17 | Order statistics by Fenwick descent | Partial | [FenwickOrder](../AlgorithmAnalysis/DataStructures/FenwickOrder.lean) · Single descent with a tight bound. Repeated removal and Josephus clients remain. | [CSES · List Removals](https://cses.fi/problemset/task/1749) |
| 18 | Segment tree boundary search | Covered | [SegmentBoundary](../AlgorithmAnalysis/DataStructures/SegmentBoundary.lean) · Monotone prefix crossing in an ordered monoid | [CSES · Hotel Queries](https://cses.fi/problemset/task/1143) |
| 19 | Lazy segment tree | Covered | [LazyRange](../AlgorithmAnalysis/DataStructures/LazyRange.lean) · Affine tags including assignment and addition | [CSES · Range Updates and Sums](https://cses.fi/problemset/task/1735) |
| 20 | Two Fenwick trees for range sums | Covered | [FenwickOrder](../AlgorithmAnalysis/DataStructures/FenwickOrder.lean) · Dual trees with exact prefix-read counts | [USACO Guide · Platinum](https://usaco.guide/plat/RURQ) |
| 21 | Sparse segment tree | Covered | [LazyRange](../AlgorithmAnalysis/DataStructures/LazyRange.lean) · Bound on live nodes in the final root. Physical persistent allocation is separate. | [USACO Guide · Platinum](https://usaco.guide/plat/sparse-segtree) |
| 22 | Sliding median and absolute cost | Open |  | [CSES · Sliding Window Median](https://cses.fi/problemset/task/1076) |
| 23 | Offline distinct counts | Partial | [Distinct](../AlgorithmAnalysis/DataStructures/Distinct.lean) · Latest-marker invariant and exact number of changes. Saved versions replace offline buckets. | [CSES · Distinct Values Queries](https://cses.fi/problemset/task/1734) |
| 24 | Mo’s algorithm | Partial | [Mo](../AlgorithmAnalysis/Sequences/Mo.lean) · Sorting, permutation and endpoint bound. See the [tight grid example](../AlgorithmAnalysis/Sequences/MoGrid.lean). Window maintenance for distinct counts remains. | [CF 86D](https://codeforces.com/problemset/problem/86/D) |
| 25 | Square-root decomposition | Open |  | [USACO Guide · Platinum](https://usaco.guide/plat/sqrt) |
| 26 | Wavelet tree | Open |  | [Library Checker · range kth smallest](https://judge.yosupo.jp/problem/range_kth_smallest) |
| 27 | Persistent frequency trees | Partial | [Distinct](../AlgorithmAnalysis/DataStructures/Distinct.lean) · Online distinct counts from saved roots. Selection by subtracting frequency versions remains. | [Library Checker · range kth smallest](https://judge.yosupo.jp/problem/range_kth_smallest) |
| 28 | Implicit treap | Open |  | [CSES · Reversals and Sums](https://cses.fi/problemset/task/2074) |
| 29 | Segment tree beats | Open |  | [USACO Guide · Advanced](https://usaco.guide/adv/segtree-beats) |

## Trees

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 30 | Euler-tour subtree intervals | Partial | [Subtree](../AlgorithmAnalysis/DataStructures/Subtree.lean) · Path prefix iff interval containment on a rooted forest. Conversion from adjacency and Fenwick integration remain. | [CSES · Subtree Queries](https://cses.fi/problemset/task/1137) |
| 31 | Tree DP with rerooting | Partial | [Reroot](../AlgorithmAnalysis/DataStructures/Reroot.lean) · All distance sums for arbitrary degree. The generic product-fold extension remains. | [CSES · Tree Distances II](https://cses.fi/problemset/task/1133) |
| 32 | Tree matching | Partial | [TreeMatching](../AlgorithmAnalysis/DataStructures/TreeMatching.lean) · Matching and cover cardinalities, feasibility and duality. Explicit edge reconstruction remains. | [CSES · Tree Matching](https://cses.fi/problemset/task/1130) |
| 33 | Two-sweep tree diameter | Open |  | [CSES · Tree Diameter](https://cses.fi/problemset/task/1131) |
| 34 | Tree difference arrays | Open |  | [CSES · Counting Paths](https://cses.fi/problemset/task/1136) |
| 35 | Small-to-large merging | Open |  | [CSES · Distinct Colors](https://cses.fi/problemset/task/1139) |
| 36 | Centroid decomposition | Open |  | [CSES · Fixed-Length Paths I](https://cses.fi/problemset/task/2080) |
| 37 | Virtual trees | Open |  | [USACO Guide · Platinum](https://usaco.guide/plat/VT) |
| 38 | Kruskal reconstruction tree | Open |  | [CSES · New Roads Queries](https://cses.fi/problemset/task/2101) |
| 39 | Tarjan’s offline LCA | Open |  | [CP-Algorithms](https://cp-algorithms.com/graph/lca_tarjan.html) |
| 40 | Rooted tree isomorphism | Open |  | [Library Checker · rooted tree isomorphism classification](https://judge.yosupo.jp/problem/rooted_tree_isomorphism_classification) |
| 41 | Full heavy-light preprocessing | Open |  | [USACO Guide · Platinum](https://usaco.guide/plat/hld) |

## Graph algorithms

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 42 | Grid flood fill | Covered | [Flood](../AlgorithmAnalysis/Graphs/Traversal/Flood.lean) · Grid neighbors, connectivity labels and a unique representative for each open region | [CSES · Counting Rooms](https://cses.fi/problemset/task/1192) |
| 43 | Functional graph decomposition | Open |  | [CSES · Planets Queries II](https://cses.fi/problemset/task/1160) |
| 44 | Shortest paths with one discount | Partial | [Discount](../AlgorithmAnalysis/Graphs/Paths/Discount.lean) · Certified two-distance scan with a signed Floyd wrapper. Sparse two-run Dijkstra and a layered-graph comparison remain. | [CSES · Flight Discount](https://cses.fi/problemset/task/1195) |
| 45 | Counting shortest routes | Open |  | [CSES · Investigation](https://cses.fi/problemset/task/1202) |
| 46 | k shortest walks | Open |  | [CSES · Flight Routes](https://cses.fi/problemset/task/1196) |
| 47 | Condensation DAG optimization | Open |  | [CSES · Coin Collector](https://cses.fi/problemset/task/1686) |
| 48 | Offline dynamic connectivity by rollback DSU | Open |  | [CSES · Dynamic Connectivity](https://cses.fi/problemset/task/2133) |
| 49 | Union-find with potentials | Open |  | [Library Checker · unionfind with potential](https://judge.yosupo.jp/problem/unionfind_with_potential) |
| 50 | Min-cost flow | Open |  | [CSES · Parcel Delivery](https://cses.fi/problemset/task/2121) |
| 51 | Circulation with lower bounds | Open |  | [CP-Algorithms](https://cp-algorithms.com/graph/flow_with_demands.html) |
| 52 | Directed minimum spanning tree | Open |  | [Library Checker · directedmst](https://judge.yosupo.jp/problem/directedmst) |
| 53 | Strict second-best spanning tree | Open |  | [CP-Algorithms](https://cp-algorithms.com/graph/second_best_mst.html) |
| 54 | Dominator tree | Open |  | [Library Checker · dominatortree](https://judge.yosupo.jp/problem/dominatortree) |
| 55 | Bron–Kerbosch clique enumeration | Open |  | [KACTL · MaximalCliques](https://github.com/kth-competitive-programming/kactl/blob/main/content/graph/MaximalCliques.h) |
| 56 | De Bruijn sequences | Open |  | [CSES · De Bruijn Sequence](https://cses.fi/problemset/task/1692) |

## Dynamic programming

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 57 | Digit DP | Covered | [Digits](../AlgorithmAnalysis/DynamicProgramming/Digits.lean) · Fixed-width words and integer intervals, with a separate state for padding and a canonical single digit for zero | [CSES · Counting Numbers](https://cses.fi/problemset/task/2220) |
| 58 | Subset DP for elevator rides | Open |  | [CSES · Elevator Rides](https://cses.fi/problemset/task/1653) |
| 59 | Counting perfect matchings by masks | Open |  | [AtCoder DP O - Matching](https://atcoder.jp/contests/dp/tasks/dp_o) |
| 60 | Hamiltonian path counting | Open |  | [CSES · Hamiltonian Flights](https://cses.fi/problemset/task/1690) |
| 61 | Broken-profile tiling DP | Open |  | [CSES · Counting Tilings](https://cses.fi/problemset/task/2181) |
| 62 | Sum over subsets DP | Covered | [Mask](../AlgorithmAnalysis/Arithmetic/Mask.lean) · Subset and superset transforms and inversion over any abelian group with exact butterfly counts | [CSES · SOS Bit Problem](https://cses.fi/problemset/task/1654) |
| 63 | Submask enumeration | Covered | [Enumeration](../AlgorithmAnalysis/Sequences/Enumeration.lean) · Distinct masks and exact count for nested visits | [CP-Algorithms](https://cp-algorithms.com/algebra/all-submasks.html) |
| 64 | Bounded knapsack | Partial | [Bounded](../AlgorithmAnalysis/DynamicProgramming/Bounded.lean) · Binary grouping with a minimum bundle count. The monotone-queue version remains. | [CP-Algorithms](https://cp-algorithms.com/dynamic_programming/knapsack.html) |
| 65 | DP with sliding prefix sums | Covered | [Candies](../AlgorithmAnalysis/DynamicProgramming/Candies.lean) · Exact and modular counts with a sliding prefix row | [AtCoder DP M - Candies](https://atcoder.jp/contests/dp/tasks/dp_m) |
| 66 | Monotone convex hull trick | Open |  | [AtCoder DP Z - Frog 3](https://atcoder.jp/contests/dp/tasks/dp_z) |
| 67 | Li Chao tree | Covered | [LiChao](../AlgorithmAnalysis/DataStructures/LiChao.lean) · Integer coordinates in a power-of-two interval, arbitrary insertion and query order | [CSES · Monster Game II](https://cses.fi/problemset/task/2085) |
| 68 | Divide-and-conquer DP optimization | Open |  | [CSES · Subarray Squares](https://cses.fi/problemset/task/2086) |
| 69 | General Knuth optimization | Open |  | [AtCoder DP N - Slimes](https://atcoder.jp/contests/dp/tasks/dp_n) |
| 70 | Expected completion time by DP | Open |  | [AtCoder DP J - Sushi](https://atcoder.jp/contests/dp/tasks/dp_j) |

## Strings

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 71 | Manacher’s algorithm | Covered | [Manacher](../AlgorithmAnalysis/Sequences/Manacher.lean) · Both radius arrays, the leftmost longest substring and a sharp simultaneous comparison bound | [CSES · Longest Palindrome](https://cses.fi/problemset/task/1111) |
| 72 | Suffix automaton | Open |  | [CSES · Distinct Substrings](https://cses.fi/problemset/task/2105) |
| 73 | Palindromic tree (eertree) | Open |  | [CSES · All Palindromes](https://cses.fi/problemset/task/3138) |
| 74 | Duval’s Lyndon factorization | Open |  | [CSES · Minimal Rotation](https://cses.fi/problemset/task/1110) |
| 75 | Dynamic palindrome queries | Open |  | [CSES · Palindrome Queries](https://cses.fi/problemset/task/2420) |
| 76 | Pattern automaton DP | Open |  | [CSES · Required Substring](https://cses.fi/problemset/task/1112) |
| 77 | Inverse Burrows–Wheeler transform | Open |  | [CSES · String Transform](https://cses.fi/problemset/task/1113) |
| 78 | Substring comparison via LCP and RMQ | Partial | [PrefixOrder](../AlgorithmAnalysis/Advanced/PrefixOrder.lean) · Queries on rank and adjacent LCP tables. End-to-end construction from text remains. | [CSES · Repeating Substring](https://cses.fi/problemset/task/2106) |

## Number theory and counting

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 79 | Sieve of Eratosthenes | Partial | [Sieve](../AlgorithmAnalysis/Arithmetic/Sieve.lean) · Least factors and exact markings, including segmentation. Initialization and a standalone asymptotic summation remain. | [Library Checker · enumerate primes](https://judge.yosupo.jp/problem/enumerate_primes) |
| 80 | Linear sieve | Open |  | [CSES · Counting Divisors](https://cses.fi/problemset/task/1713) |
| 81 | Extended Euclid and modular inverse | Covered | [Bezout](../AlgorithmAnalysis/Arithmetic/Bezout.lean) · Euclidean witnesses, inverse or impossibility and exact quotient count | [CP-Algorithms · Extended Euclid](https://cp-algorithms.com/algebra/extended-euclid-algorithm.html) |
| 82 | Chinese remainder merging | Covered | [Bezout](../AlgorithmAnalysis/Arithmetic/Bezout.lean) · Full class modulo a supplied lcm, including inconsistent and zero-modulus cases | [CP-Algorithms](https://cp-algorithms.com/algebra/chinese-remainder-theorem.html) |
| 83 | Totient and Möbius sieves | Open |  | [CSES · Counting Coprime Pairs](https://cses.fi/problemset/task/2417) |
| 84 | Factorials and inverse factorials | Covered | [Factorials](../AlgorithmAnalysis/Arithmetic/Factorials.lean) · Prime modulus threshold, binomial queries and [repeated-letter word counts](https://cses.fi/problemset/task/1715) with a single shared inversion | [CSES · Binomial Coefficients](https://cses.fi/problemset/task/1079) |
| 85 | Floor sum | Covered | [FloorSum](../AlgorithmAnalysis/Arithmetic/FloorSum.lean) · Signed intervals and coefficients, lattice-point reciprocity and sharp Euclidean round counts | [AtCoder C - Floor Sum](https://atcoder.jp/contests/practice2/tasks/practice2_c) |
| 86 | Inclusion–exclusion | Open |  | [CSES · Prime Multiples](https://cses.fi/problemset/task/2185) |
| 87 | Burnside orbit counting | Open |  | [CSES · Counting Necklaces](https://cses.fi/problemset/task/2209) |
| 88 | Matrix-tree theorem | Open |  | [Library Checker · counting spanning tree undirected](https://judge.yosupo.jp/problem/counting_spanning_tree_undirected) |

## Linear algebra and bit operations

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 89 | Gaussian elimination | Open |  | [CSES · System of Linear Equations](https://cses.fi/problemset/task/3154) |
| 90 | Matrix exponentiation over semirings | Open |  | [CSES · Graph Paths I](https://cses.fi/problemset/task/1723) |
| 91 | XOR basis | Open |  | [USACO Guide · Advanced](https://usaco.guide/adv/xor-basis) |
| 92 | Binary trie for XOR queries | Open |  | [CSES · Maximum Xor Subarray](https://cses.fi/problemset/task/1655) |
| 93 | Number-theoretic transform | Open |  | [AtCoder F - Convolution](https://atcoder.jp/contests/practice2/tasks/practice2_f) |
| 94 | Fast Walsh–Hadamard transform | Covered | [Mask](../AlgorithmAnalysis/Arithmetic/Mask.lean) · OR, AND and scaled XOR convolution over commutative rings, exact integer division and a criterion for Walsh injectivity | [Library Checker · bitwise xor convolution](https://judge.yosupo.jp/problem/bitwise_xor_convolution) |
| 95 | Berlekamp–Massey for sequences | Open |  | [Library Checker · find linear recurrence](https://judge.yosupo.jp/problem/find_linear_recurrence) |
| 96 | Fast nth term of a recurrence | Open |  | [Library Checker · kth term of linearly recurrent sequence](https://judge.yosupo.jp/problem/kth_term_of_linearly_recurrent_sequence) |
| 97 | Gray code generation | Covered | [Enumeration](../AlgorithmAnalysis/Sequences/Enumeration.lean) · Completeness, uniqueness, one-bit adjacency, word emissions and bit writes | [CSES · Gray Code](https://cses.fi/problemset/task/2205) |

## Games and geometry

| # | Target | Status | Proof and scope | Practice or reference |
| ---: | --- | --- | --- | --- |
| 98 | Nim and Sprague–Grundy | Covered | [Grundy](../AlgorithmAnalysis/DynamicProgramming/Grundy.lean) · Disjoint sums, normal-play classification, winning Nim moves and the [DAG table](../AlgorithmAnalysis/Advanced/GameTable.lean) | [CSES · Nim Game I](https://cses.fi/problemset/task/1730) |
| 99 | Games with draws | Open |  | [CP-Algorithms](https://cp-algorithms.com/game_theory/games_on_graphs.html) |
| 100 | Shoelace formula and lattice area | Partial | [Taxicab](../AlgorithmAnalysis/Advanced/Taxicab.lean) · Signed shoelace and origin independence. The lattice boundary and Pick results remain. | [CSES · Polygon Area](https://cses.fi/problemset/task/2191) |
| 101 | Point in polygon | Open |  | [CSES · Point in Polygon](https://cses.fi/problemset/task/2192) |
| 102 | Rotating calipers | Open |  | [Library Checker · furthest pair](https://judge.yosupo.jp/problem/furthest_pair) |
| 103 | Rectangle union by sweep line | Open |  | [CSES · Area of Rectangles](https://cses.fi/problemset/task/1741) |
| 104 | Orthogonal intersection counting | Open |  | [CSES · Intersection Points](https://cses.fi/problemset/task/1740) |
| 105 | Manhattan diameter | Covered | [Taxicab](../AlgorithmAnalysis/Advanced/Taxicab.lean) · Maximum of two attained projection spans for every nonempty input | [CSES · Maximum Manhattan Distances](https://cses.fi/problemset/task/3410) |
| 106 | Minkowski sum of convex polygons | Open |  | [CP-Algorithms](https://cp-algorithms.com/geometry/minkowski.html) |
