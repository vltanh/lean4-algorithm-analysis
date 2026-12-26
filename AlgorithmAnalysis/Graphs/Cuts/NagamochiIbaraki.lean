module
-- Adapted from formal-network-science/lean4-nagamochi1992 at
-- 8b0d817a1ef2a510cde1fa489c44a80cf36e13da (Apache-2.0). See NOTICE.

public import AlgorithmAnalysis.RAM.HollowHeap.Program

@[expose] public section

/-! # Nagamochi and Ibaraki cut programs

The texts of the programs, from the scan of a graph to the computations of Theorems 4.1 and 5.1 and
their corollaries. A pointer is a natural number: `0` points to nothing, and `i + 1` points to the
entry `i` of an array.

The memory holds the input (`n`, `m`, and the arrays `u`, `v`, `c`), and a current graph `G'`:

* the nodes of `G'` are the first `N` entries of the array `node`, and its edges are the first `M`
  entries of the array `eid`; nodes and edges keep the numbers that they have in the input;
* `a` and `b` give the ends in `G'` of an edge, and `w` its capacity;
* `rep` gives for each node of the input the node of `G'` into which it is contracted;
* `side` marks with ones the nodes of the input on one side of the best cut found, and `k` is the
  value of this cut, in the register of natural numbers or in that of real numbers. -/


namespace AlgorithmAnalysis.NagamochiIbaraki

open RAM RAM.Program RAM.HollowHeap

/-! ### Lists of edges incident to a node -/

/-- For each edge `e` of `G'` in turn, a new entry `h` in the list of the node `p[e]`: the edge `e`
leads to `p'[e]`. -/
def addHalfEdges (p p' : String) : Program :=
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    "x" ≔ p⟪"e"⟫ ;;
    "hto"⟦"h"⟧ ≔ p'⟪"e"⟫ ;;
    "hedge"⟦"h"⟧ ≔ "e" ;;
    "hnext"⟦"h"⟧ ≔ "hhead"⟪"x"⟫ ;;
    "hhead"⟦"x"⟧ ≔ .succ "h" ;;
    "h" ≔ .succ "h")

/-- The lists of the edges incident to the nodes of `G'`. The list of `x` starts at `hhead[x]` and
goes on by `hnext`; its entry `h` stands for the edge `hedge[h]`, which leads to `hto[h]`. -/
def buildLists : Program :=
  forLt "j" "N" ("hhead"⟦"node"⟪"j"⟫⟧ ≔ 𝟎) ;;
  "h" ≔ 𝟎 ;;
  addHalfEdges "a" "b" ;;
  addHalfEdges "b" "a"

/-! ### FOREST -/

/-- The node `y` enters the bucket of its label `r[y]`. -/
def pushBucket : Program :=
  "bnode"⟦"z"⟧ ≔ "y" ;;
  "bnext"⟦"z"⟧ ≔ "bhead"⟪"r"⟪"y"⟫⟫ ;;
  "bhead"⟦"r"⟪"y"⟫⟧ ≔ .succ "z" ;;
  "z" ≔ .succ "z"

/-- `x` becomes an unscanned node of largest label. Buckets keep the entries of nodes that have been
scanned, or whose label has grown since; `top` is at least the largest label. -/
def popBucket : Program :=
  "found" ≔ 𝟎 ;;
  .loop ("found" =ₙ 𝟎) (
    .cond ("bhead"⟪"top"⟫ =ₙ 𝟎)
      ("top" ≔ .pred "top")
      ("x" ≔ "bnode"⟪.pred ("bhead"⟪"top"⟫)⟫ ;;
        "bhead"⟦"top"⟧ ≔ "bnext"⟪.pred ("bhead"⟪"top"⟫)⟫ ;;
        .cond ("done"⟪"x"⟫ =ₙ 𝟎) ("found" ≔ 𝟏) .skip))

/-- Lines 6 to 10 of FOREST: the edges between `x` and the unscanned nodes are scanned, in the order
of the list of `x`. Lines 6 and 7 take them neighbour by neighbour, which gives the same results
(`forest_iff_ungrouped`). -/
def scanNode : Program :=
  "h" ≔ "hhead"⟪"x"⟫ ;;
  .loop (𝟎 <ₙ "h") (
    "y" ≔ "hto"⟪.pred "h"⟫ ;;
    .cond ("done"⟪"y"⟫ =ₙ 𝟎)
      ("r"⟦"y"⟧ ≔ .succ ("r"⟪"y"⟫) ;;
        "q"⟦"hedge"⟪.pred "h"⟫⟧ ≔ "r"⟪"y"⟫ ;;
        pushBucket ;;
        .cond ("top" <ₙ "r"⟪"y"⟫) ("top" ≔ "r"⟪"y"⟫) .skip)
      .skip ;;
    "h" ≔ "hnext"⟪.pred "h"⟫)

/-- FOREST on `G'`. The edge `e` is in `E_{q[e]}`, and `comps` counts the nodes that are scanned
with the label `0`, one for each connected component. -/
def forest : Program :=
  buildLists ;;
  "j" ≔ 𝟎 ;;
  .loop ("j" <ₙ .succ "M") ("bhead"⟦"j"⟧ ≔ 𝟎 ;; "j" ≔ .succ "j") ;;
  "z" ≔ 𝟎 ;;
  forLt "j" "N" (
    "y" ≔ "node"⟪"j"⟫ ;; "r"⟦"y"⟧ ≔ 𝟎 ;; "done"⟦"y"⟧ ≔ 𝟎 ;; pushBucket) ;;
  "top" ≔ 𝟎 ;;
  "comps" ≔ 𝟎 ;;
  forLt "j" "N" (
    popBucket ;;
    .cond ("r"⟪"x"⟫ =ₙ 𝟎) ("comps" ≔ .succ "comps") .skip ;;
    "done"⟦"x"⟧ ≔ 𝟏 ;;
    scanNode)

/-! ### CAPFOREST -/

/-- Lines 6 to 10 of CAPFOREST: the edges between `x` and the unscanned nodes are scanned, in the
order of the list of `x`, as in `scanNode`. -/
def capScanNode : Program :=
  "h" ≔ "hhead"⟪"x"⟫ ;;
  .loop (𝟎 <ₙ "h") (
    "y" ≔ "hto"⟪.pred "h"⟫ ;;
    .cond ("done"⟪"y"⟫ =ₙ 𝟎)
      ("r"⟦"y"⟧ ≔ᵣ "r"⟪"y"⟫ᵣ +ᵣ "w"⟪"hedge"⟪.pred "h"⟫⟫ᵣ ;;
        "q"⟦"hedge"⟪.pred "h"⟫⟧ ≔ᵣ "r"⟪"y"⟫ᵣ ;;
        heapIncrease)
      .skip ;;
    "h" ≔ "hnext"⟪.pred "h"⟫)

/-- CAPFOREST on `G'` with the capacities `w`. -/
def capforest : Program :=
  buildLists ;;
  heapInit ;;
  forLt "j" "N" (
    "y" ≔ "node"⟪"j"⟫ ;; "r"⟦"y"⟧ ≔ᵣ .zero ;; "done"⟦"y"⟧ ≔ 𝟎 ;; heapInsert) ;;
  forLt "j" "N" (heapDeleteMax ;; "done"⟦"x"⟧ ≔ 𝟏 ;; capScanNode)

/-! ### The loop of TESTEC and MINCUT -/

/-- `δ(G')` for TESTEC. The node `wmin` attains it, `better` says whether it is less than `k`, which
stands for `+∞` as long as `has` is `0`, `k` becomes the minimum of both, and `pos` says whether
`δ(G') > 0`. -/
def measureNat : Program :=
  forLt "j" "N" ("deg"⟦"node"⟪"j"⟫⟧ ≔ 𝟎) ;;
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    "deg"⟦"a"⟪"e"⟫⟧ ≔ .succ ("deg"⟪"a"⟪"e"⟫⟫) ;;
    "deg"⟦"b"⟪"e"⟫⟧ ≔ .succ ("deg"⟪"b"⟪"e"⟫⟫)) ;;
  "wmin" ≔ "node"⟪𝟎⟫ ;;
  forLt "j" "N" (
    .cond ("deg"⟪"node"⟪"j"⟫⟫ <ₙ "deg"⟪"wmin"⟫) ("wmin" ≔ "node"⟪"j"⟫) .skip) ;;
  "d" ≔ "deg"⟪"wmin"⟫ ;;
  "better" ≔ 𝟎 ;;
  .cond ("has" =ₙ 𝟎) ("better" ≔ 𝟏) (.cond ("d" <ₙ "k") ("better" ≔ 𝟏) .skip) ;;
  .cond (𝟎 <ₙ "better") ("k" ≔ "d") .skip ;;
  "pos" ≔ 𝟎 ;;
  .cond (𝟎 <ₙ "d") ("pos" ≔ 𝟏) .skip

/-- `δ(N')` for MINCUT, as in `measureNat`. -/
def measureReal : Program :=
  forLt "j" "N" ("deg"⟦"node"⟪"j"⟫⟧ ≔ᵣ .zero) ;;
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    "deg"⟦"a"⟪"e"⟫⟧ ≔ᵣ "deg"⟪"a"⟪"e"⟫⟫ᵣ +ᵣ "w"⟪"e"⟫ᵣ ;;
    "deg"⟦"b"⟪"e"⟫⟧ ≔ᵣ "deg"⟪"b"⟪"e"⟫⟫ᵣ +ᵣ "w"⟪"e"⟫ᵣ) ;;
  "wmin" ≔ "node"⟪𝟎⟫ ;;
  forLt "j" "N" (
    .cond ("deg"⟪"node"⟪"j"⟫⟫ᵣ <ᵣ "deg"⟪"wmin"⟫ᵣ) ("wmin" ≔ "node"⟪"j"⟫) .skip) ;;
  "d" ≔ᵣ "deg"⟪"wmin"⟫ᵣ ;;
  "better" ≔ 𝟎 ;;
  .cond ("has" =ₙ 𝟎) ("better" ≔ 𝟏) (.cond ("d" <ᵣ "k") ("better" ≔ 𝟏) .skip) ;;
  .cond (𝟎 <ₙ "better") ("k" ≔ᵣ "d") .skip ;;
  "pos" ≔ 𝟎 ;;
  .cond (.zero <ᵣ "d") ("pos" ≔ 𝟏) .skip

/-- An edge `(x, y)` of the set `E_{δ(G')}`. -/
def chooseNat : Program :=
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    .cond ("q"⟪"e"⟫ =ₙ "d") ("x" ≔ "a"⟪"e"⟫ ;; "y" ≔ "b"⟪"e"⟫) .skip)

/-- An edge `(x, y)` with `q(e) ≥ δ(N')`. -/
def chooseReal : Program :=
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    .cond ("q"⟪"e"⟫ᵣ <ᵣ "d") .skip ("x" ≔ "a"⟪"e"⟫ ;; "y" ≔ "b"⟪"e"⟫))

/-- If `δ(G') < k`, then `F := E'(wmin)`: `side` marks the nodes contracted into `wmin`. -/
def record : Program :=
  .cond (𝟎 <ₙ "better")
    ("has" ≔ 𝟏 ;;
      forLt "i" "n" (.cond ("rep"⟪"i"⟫ =ₙ "wmin") ("side"⟦"i"⟧ ≔ 𝟏) ("side"⟦"i"⟧ ≔ 𝟎)))
    .skip

/-- `G' := G'/{x, y}`. -/
def contractNodes : Program :=
  forLt "i" "n" (.cond ("rep"⟪"i"⟫ =ₙ "y") ("rep"⟦"i"⟧ ≔ "x") .skip) ;;
  "t" ≔ 𝟎 ;;
  forLt "j" "N" (
    .cond ("node"⟪"j"⟫ =ₙ "y") .skip ("node"⟦"t"⟧ ≔ "node"⟪"j"⟫ ;; "t" ≔ .succ "t")) ;;
  "N" ≔ "t" ;;
  "t" ≔ 𝟎 ;;
  forLt "j" "M" (
    "e" ≔ "eid"⟪"j"⟫ ;;
    .cond ("a"⟪"e"⟫ =ₙ "y") ("a"⟦"e"⟧ ≔ "x") .skip ;;
    .cond ("b"⟪"e"⟫ =ₙ "y") ("b"⟦"e"⟧ ≔ "x") .skip ;;
    .cond ("a"⟪"e"⟫ =ₙ "b"⟪"e"⟫) .skip ("eid"⟦"t"⟧ ≔ "e" ;; "t" ≔ .succ "t")) ;;
  "M" ≔ "t"

/-- `go` says whether the loop goes on: `|V'| ≥ 3` and `δ(G') > 0`. -/
def setGo : Program :=
  "go" ≔ 𝟎 ;;
  .cond (.succ 𝟏 <ₙ "N") (.cond (𝟎 <ₙ "pos") ("go" ≔ 𝟏) .skip) .skip

/-- The loop of TESTEC and of MINCUT, on the current graph. `measure` computes the minimum degree,
and `choose` applies FOREST or CAPFOREST and chooses the edge to contract. The minimum degree of
each graph is recorded as soon as the graph is made. -/
def contractions (measure choose : Program) : Program :=
  "has" ≔ 𝟎 ;;
  forLt "i" "n" ("rep"⟦"i"⟧ ≔ "i") ;;
  measure ;; record ;; setGo ;;
  .loop (𝟎 <ₙ "go") (choose ;; contractNodes ;; measure ;; record ;; setGo)

/-- TESTEC on the current graph. -/
def testec : Program := contractions measureNat (forest ;; chooseNat)

/-- MINCUT on the current graph. -/
def mincut : Program := contractions measureReal (capforest ;; chooseReal)

/-! ### Preparations and results -/

/-- The nodes of the input become those of the current graph. -/
def loadNodes : Program :=
  "N" ≔ "n" ;; forLt "i" "n" ("node"⟦"i"⟧ ≔ "i")

/-- The input becomes the current graph. -/
def loadGraph : Program :=
  loadNodes ;;
  "M" ≔ "m" ;;
  forLt "e" "m" ("eid"⟦"e"⟧ ≔ "e" ;; "a"⟦"e"⟧ ≔ "u"⟪"e"⟫ ;; "b"⟦"e"⟧ ≔ "v"⟪"e"⟫)

/-- `F` becomes the set of the edges of the input between the nodes marked by `side` and the other
nodes. -/
def markCut : Program :=
  forLt "e" "m" (
    .cond ("side"⟪"u"⟪"e"⟫⟫ =ₙ "side"⟪"v"⟪"e"⟫⟫) ("F"⟦"e"⟧ ≔ 𝟎) ("F"⟦"e"⟧ ≔ 𝟏))

/-- The result for a disconnected graph: `λ(G) = 0` and `F = ∅`. -/
def disconnected : Program :=
  "k" ≔ 𝟎 ;; forLt "e" "m" ("F"⟦"e"⟧ ≔ 𝟎)

/-- The list of the edges of each set `E_i` that FOREST returned: it starts at `lhead[i]`. -/
def buildClasses : Program :=
  "i" ≔ 𝟎 ;;
  .loop ("i" <ₙ .succ "m") ("lhead"⟦"i"⟧ ≔ 𝟎 ;; "i" ≔ .succ "i") ;;
  forLt "e" "m" (
    "lnext"⟦"e"⟧ ≔ "lhead"⟪"q"⟪"e"⟫⟫ ;; "lhead"⟦"q"⟪"e"⟫⟧ ≔ .succ "e")

/-- The graph `G_K = (V, E_1 ∪ ⋯ ∪ E_K)` becomes the current graph. -/
def loadPrefix : Program :=
  loadNodes ;;
  "M" ≔ 𝟎 ;;
  .cond ("m" <ₙ "K") ("l" ≔ "m") ("l" ≔ "K") ;;
  forLt "i" "l" (
    "c" ≔ "lhead"⟪.succ "i"⟫ ;;
    .loop (𝟎 <ₙ "c") (
      "e" ≔ .pred "c" ;;
      "a"⟦"e"⟧ ≔ "u"⟪"e"⟫ ;;
      "b"⟦"e"⟧ ≔ "v"⟪"e"⟫ ;;
      "eid"⟦"M"⟧ ≔ "e" ;;
      "M" ≔ .succ "M" ;;
      "c" ≔ "lnext"⟪"e"⟫))

/-- `K := 2K`. -/
def doubleBound : Program :=
  "i" ≔ "K" ;; .loop (𝟎 <ₙ "i") ("K" ≔ .succ "K" ;; "i" ≔ .pred "i")

/-- The entry `h` of the list of `x` is read: it stands for an edge `e` from `x` to `y`. If an edge
between `x` and `y` is kept already, which `seen[y] = x + 1` says, then `kept[y]` is this edge, and
the capacity of `e` is added to its own. Otherwise `e` is kept. -/
def mergeEntry : Program :=
  "y" ≔ "hto"⟪.pred "h"⟫ ;;
  "e" ≔ "hedge"⟪.pred "h"⟫ ;;
  .cond ("seen"⟪"y"⟫ =ₙ .succ "x")
    ("w"⟦"kept"⟪"y"⟫⟧ ≔ᵣ "w"⟪"kept"⟪"y"⟫⟫ᵣ +ᵣ "c"⟪"e"⟫ᵣ)
    ("seen"⟦"y"⟧ ≔ .succ "x" ;;
      "kept"⟦"y"⟧ ≔ "e" ;;
      "w"⟦"e"⟧ ≔ᵣ "c"⟪"e"⟫ᵣ ;;
      "eid"⟦"M"⟧ ≔ "e" ;;
      "M" ≔ .succ "M") ;;
  "h" ≔ "hnext"⟪.pred "h"⟫

/-- The edges of the input become those of the current graph, each with its smaller end in `a` and
its larger end in `b`. The lists of the ends `a`, and the marks of the ends `b`, are emptied. -/
def orientEdges : Program :=
  "M" ≔ "m" ;;
  forLt "e" "m" (
    "eid"⟦"e"⟧ ≔ "e" ;;
    .cond ("u"⟪"e"⟫ <ₙ "v"⟪"e"⟫)
      ("a"⟦"e"⟧ ≔ "u"⟪"e"⟫ ;; "b"⟦"e"⟧ ≔ "v"⟪"e"⟫)
      ("a"⟦"e"⟧ ≔ "v"⟪"e"⟫ ;; "b"⟦"e"⟧ ≔ "u"⟪"e"⟫) ;;
    "hhead"⟦"a"⟪"e"⟫⟧ ≔ 𝟎 ;;
    "seen"⟦"b"⟪"e"⟫⟧ ≔ 𝟎)

/-- The parallel edges of the input are merged: the current graph keeps one edge of each set `E_xy`,
and `w` gives it the sum of the capacities. The nodes are reached through the edges, so that the
time does not depend on their number: the list of a node `x` has the edges whose smaller end is `x`,
and it is read when the first of them comes, then emptied. -/
def mergeParallel : Program :=
  orientEdges ;;
  "h" ≔ 𝟎 ;;
  addHalfEdges "a" "b" ;;
  "M" ≔ 𝟎 ;;
  forLt "i" "m" (
    "x" ≔ "a"⟪"i"⟫ ;;
    "h" ≔ "hhead"⟪"x"⟫ ;;
    .loop (𝟎 <ₙ "h") mergeEntry ;;
    "hhead"⟦"x"⟧ ≔ 𝟎)

/-- The input, with its parallel edges merged, becomes the current graph. -/
def mergeEdges : Program :=
  loadNodes ;; mergeParallel

/-- The number `T = ⌊p/n⌋ + ⌊log₂ n⌋ + 1`, for `p` the number of edges of the current graph. -/
def threshold : Program :=
  "T" ≔ 𝟏 ;;
  "i" ≔ "M" ;;
  .loop ("n" <ₙ .succ "i") (
    "T" ≔ .succ "T" ;;
    "l" ≔ "n" ;;
    .loop (𝟎 <ₙ "l") ("i" ≔ .pred "i" ;; "l" ≔ .pred "l")) ;;
  "i" ≔ "n" ;;
  .loop (𝟏 <ₙ "i") (
    "T" ≔ .succ "T" ;;
    "l" ≔ "i" ;;
    "i" ≔ 𝟎 ;;
    .loop (𝟏 <ₙ "l") ("l" ≔ .pred (.pred "l") ;; "i" ≔ .succ "i"))

/-- `k := |F|`. -/
def countCut : Program :=
  "k" ≔ 𝟎 ;; forLt "e" "m" (.cond ("F"⟪"e"⟫ =ₙ 𝟎) .skip ("k" ≔ .succ "k"))

/-! ### The computations of the paper -/

/-- Theorem 4.1. A graph with `|E| < |V| - 1` is disconnected. -/
def computeConnectivity : Program :=
  .cond (.succ "m" <ₙ "n") disconnected (loadGraph ;; testec ;; markCut)

/-- Section 1: the first `k` forests. -/
def sparseSubgraph : Program :=
  loadGraph ;; forest ;;
  forLt "e" "m" (.cond ("k" <ₙ "q"⟪"e"⟫) ("F"⟦"e"⟧ ≔ 𝟎) ("F"⟦"e"⟧ ≔ 𝟏))

/-- `answer` says whether `k ≥ K₀`. -/
def compareBound : Program :=
  .cond ("k" <ₙ "K₀") ("answer" ≔ 𝟎) ("answer" ≔ 𝟏)

/-- Corollary 4.1 (1). -/
def checkConnectivity : Program :=
  "K₀" ≔ "k" ;;
  loadGraph ;; forest ;; buildClasses ;;
  "K" ≔ .succ "K₀" ;;
  loadPrefix ;; testec ;; markCut ;; compareBound

/-- Corollary 4.1 (2). -/
def computeConnectivityDoubling : Program :=
  .cond (.succ "m" <ₙ "n") disconnected (
    loadGraph ;; forest ;;
    .cond (𝟏 <ₙ "comps") disconnected (
      buildClasses ;;
      "K" ≔ .succ 𝟏 ;;
      loadPrefix ;; testec ;;
      .loop ("K" <ₙ .succ "k") (doubleBound ;; loadPrefix ;; testec) ;;
      markCut))

/-- CAPFOREST on the input, for its running time. -/
def runCapforest : Program :=
  loadGraph ;; forLt "e" "m" ("w"⟦"e"⟧ ≔ᵣ "c"⟪"e"⟫ᵣ) ;; capforest

/-- Theorem 5.1. -/
def computeMinCut : Program :=
  mergeEdges ;; mincut ;; markCut

/-- The input becomes a network of unit capacities. -/
def unitCapacities : Program :=
  forLt "e" "m" ("c"⟦"e"⟧ ≔ᵣ .one)

/-- `go` says whether the doubling of Corollary 5.1 goes on: `K ≤ k` and `K ≤ T`. -/
def setGoOn : Program :=
  "go" ≔ 𝟎 ;;
  .cond ("K" <ₙ .succ "k") (.cond ("K" <ₙ .succ "T") ("go" ≔ 𝟏) .skip) .skip

/-- Corollary 5.1. -/
def computeConnectivityFast : Program :=
  .cond (.succ "m" <ₙ "n") disconnected (
    unitCapacities ;; mergeEdges ;; threshold ;;
    loadGraph ;; forest ;;
    .cond (𝟏 <ₙ "comps") disconnected (
      buildClasses ;;
      "K" ≔ .succ 𝟏 ;;
      loadPrefix ;; testec ;; setGoOn ;;
      .loop (𝟎 <ₙ "go") (doubleBound ;; loadPrefix ;; testec ;; setGoOn) ;;
      .cond ("k" <ₙ "K") markCut (computeMinCut ;; countCut)))

/-- Section 1: the test of `k`-edge-connectivity. -/
def testConnectivity : Program :=
  "K₀" ≔ "k" ;;
  unitCapacities ;; mergeEdges ;; threshold ;;
  .cond ("K₀" <ₙ .succ "T")
    (loadGraph ;; forest ;; buildClasses ;; "K" ≔ "K₀" ;; loadPrefix ;; testec)
    (computeMinCut ;; countCut) ;;
  compareBound

end AlgorithmAnalysis.NagamochiIbaraki
