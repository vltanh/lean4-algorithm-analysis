module
-- Adapted from formal-network-science/lean4-nagamochi1992 at
-- 8b0d817a1ef2a510cde1fa489c44a80cf36e13da (Apache-2.0). See NOTICE.

public import AlgorithmAnalysis.RAM.Notation

@[expose] public section

namespace AlgorithmAnalysis.RAM.HollowHeap
open Program

/-! ### A priority queue

A hollow heap: a forest of nodes, each with a rank, a key, and at most one item. An item is moved to
a new node when its key increases, and the node that it leaves becomes hollow. `where[y]` is the
node of the item `y`; `item[ν]` is `0` when the node `ν` is hollow, and one more than its item
otherwise; `kid[ν]` points to the first child of `ν` and `sib` to the next one; `roots` points to
the first root; `size` nodes have been created. -/

/-- The entries of `slot` below `N + M + 1` are emptied, and the heap has no node. -/
def heapInit : Program :=
  "size" ≔ 𝟎 ;;
  "roots" ≔ 𝟎 ;;
  forLt "j" "N" ("slot"⟦"j"⟧ ≔ 𝟎) ;;
  "i" ≔ 𝟎 ;;
  .loop ("i" <ₙ .succ "M") ("slot"⟦"j"⟧ ≔ 𝟎 ;; "j" ≔ .succ "j" ;; "i" ≔ .succ "i")

/-- A new root, for the item `y` with the key `r[y]`. Its rank and children are set elsewhere. -/
def heapNode : Program :=
  "item"⟦"size"⟧ ≔ .succ "y" ;;
  "where"⟦"y"⟧ ≔ "size" ;;
  "key"⟦"size"⟧ ≔ᵣ "r"⟪"y"⟫ᵣ ;;
  "sib"⟦"size"⟧ ≔ "roots" ;;
  "roots" ≔ .succ "size" ;;
  "size" ≔ .succ "size"

/-- INSERT: the item `y` enters the heap with the key `r[y]`. -/
def heapInsert : Program :=
  "rank"⟦"size"⟧ ≔ 𝟎 ;; "kid"⟦"size"⟧ ≔ 𝟎 ;; heapNode

/-- INCREASE: the key of the item `y` becomes `r[y]`, which is at least its former key. The new node
of the item takes the children of the former one, but for the two of highest rank. -/
def heapIncrease : Program :=
  "ν" ≔ "where"⟪"y"⟫ ;;
  "item"⟦"ν"⟧ ≔ 𝟎 ;;
  .cond (𝟏 <ₙ "rank"⟪"ν"⟫)
    ("rank"⟦"size"⟧ ≔ .pred (.pred ("rank"⟪"ν"⟫)) ;;
      "μ" ≔ .pred ("sib"⟪.pred ("kid"⟪"ν"⟫)⟫) ;;
      "kid"⟦"size"⟧ ≔ "sib"⟪"μ"⟫ ;;
      "sib"⟦"μ"⟧ ≔ 𝟎)
    ("rank"⟦"size"⟧ ≔ 𝟎 ;; "kid"⟦"size"⟧ ≔ 𝟎) ;;
  heapNode

/-- The children of the hollow root `ν` become roots to process. -/
def heapDestroy : Program :=
  "κ" ≔ "kid"⟪"ν"⟫ ;;
  .loop (𝟎 <ₙ "κ") (
    "μ" ≔ .pred "κ" ;; "κ" ≔ "sib"⟪"μ"⟫ ;; "sib"⟦"μ"⟧ ≔ "pend" ;; "pend" ≔ .succ "μ")

/-- The root `ν` is linked with the processed root of the same rank, as long as there is one: the
root of smaller key becomes the first child of the other, whose rank increases. -/
def heapLink : Program :=
  .loop (𝟎 <ₙ "slot"⟪"rank"⟪"ν"⟫⟫) (
    "μ" ≔ .pred ("slot"⟪"rank"⟪"ν"⟫⟫) ;;
    "slot"⟦"rank"⟪"ν"⟫⟧ ≔ 𝟎 ;;
    .cond ("key"⟪"ν"⟫ᵣ <ᵣ "key"⟪"μ"⟫ᵣ) ("κ" ≔ "ν" ;; "ν" ≔ "μ" ;; "μ" ≔ "κ") .skip ;;
    "sib"⟦"μ"⟧ ≔ "kid"⟪"ν"⟫ ;;
    "kid"⟦"ν"⟧ ≔ .succ "μ" ;;
    "rank"⟦"ν"⟧ ≔ .succ ("rank"⟪"ν"⟫)) ;;
  "slot"⟦"rank"⟪"ν"⟫⟧ ≔ .succ "ν" ;;
  .cond ("rank"⟪"ν"⟫ <ₙ "high") .skip ("high" ≔ .succ ("rank"⟪"ν"⟫))

/-- The processed roots become the roots of the heap, and `best` points to one of largest key. -/
def heapCollect : Program :=
  "roots" ≔ 𝟎 ;;
  "best" ≔ 𝟎 ;;
  forLt "i" "high" (
    .cond (𝟎 <ₙ "slot"⟪"i"⟫)
      ("ν" ≔ .pred ("slot"⟪"i"⟫) ;;
        "slot"⟦"i"⟧ ≔ 𝟎 ;;
        "sib"⟦"ν"⟧ ≔ "roots" ;;
        "roots" ≔ .succ "ν" ;;
        .cond ("best" =ₙ 𝟎) ("best" ≔ .succ "ν")
          (.cond ("key"⟪.pred "best"⟫ᵣ <ᵣ "key"⟪"ν"⟫ᵣ) ("best" ≔ .succ "ν") .skip))
      .skip)

/-- FINDMAX and DELETEMAX: an item of largest key leaves the heap for the register `x`. The hollow
roots are destroyed, the others linked until their ranks are distinct, and then a root has the
largest key. It becomes hollow. -/
def heapDeleteMax : Program :=
  "pend" ≔ "roots" ;;
  "high" ≔ 𝟎 ;;
  .loop (𝟎 <ₙ "pend") (
    "ν" ≔ .pred "pend" ;;
    "pend" ≔ "sib"⟪"ν"⟫ ;;
    .cond ("item"⟪"ν"⟫ =ₙ 𝟎) heapDestroy heapLink) ;;
  heapCollect ;;
  "ν" ≔ .pred "best" ;;
  "x" ≔ .pred ("item"⟪"ν"⟫) ;;
  "item"⟦"ν"⟧ ≔ 𝟎

end AlgorithmAnalysis.RAM.HollowHeap
