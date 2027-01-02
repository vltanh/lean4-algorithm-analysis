module
public import AlgorithmAnalysis.Sequences.Frequency
public import AlgorithmAnalysis.Core.Joint
public import Mathlib.Data.List.Rotate
public import AlgorithmAnalysis.Sequences.WordOrder
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Inverting the Burrows–Wheeler transform

Sort last-column symbols with their row numbers as the tie breaker.
The entry at rank i gives the first symbol of row i and a pointer to
the row obtained by rotating it one position to the left. Repeated
rotations are allowed. The primary index specifies where to start.
-/
@[expose] public section
namespace AlgorithmAnalysis.BurrowsWheeler
open AlgorithmAnalysis.Ordering

abbrev Word := List ℕ
abbrev Entry := Lex (ℕ × ℕ)
def last (w : Word) := w.getLast?.getD 0
def keys (column : Word) := column.zipIdx.map toLex

def follow (a : Array Entry) : ℕ → ℕ → Measured Unit Word
  | 0, _ => .pure []
  | n+1, i =>
    let e := ofLex (a[i]?.getD (toLex (0,0)))
    (Measured.tick Unit e.1).bind fun c => (follow a n e.2).map (c::·)

inductive Event | comparison | read

def inverse (column : Word) (start : ℕ) : Joint Event Word :=
  let z := mergeSort (keys column)
  let w := follow z.value.toArray column.length start
  ⟨w.value, fun | .comparison => z.cost | .read => w.cost⟩

theorem inverse_cost (column : Word) (start : ℕ) :
    let z := inverse column start
    z.cost .comparison ≤ Frequency.sortBudget column.length ∧ z.cost .read = column.length := by
  have reads (a : Array Entry) (n i : ℕ) : (follow a n i).cost = n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [follow,Measured.bind,Measured.map,ih,Nat.add_comm]
  have c := mergeSort_comparisons (keys column)
  have len : (keys column).length = column.length := by simp [keys]
  rw [len] at c
  refine ⟨?_,reads _ _ _⟩
  change (mergeSort (keys column)).cost ≤ _
  unfold Frequency.sortBudget
  omega

variable {w : Word} {xs : List Word}

def row (xs : List Word) (e : Entry) :=
  (ofLex e).1 :: (xs[(ofLex e).2]?.getD []).dropLast

private theorem rotate_all (w : Word) (k : ℕ) :
    (w.cyclicPermutations.map (·.rotate k)).Perm w.cyclicPermutations := by
  have eq : w.cyclicPermutations.map (·.rotate k) = (w.rotate k).cyclicPermutations := by
    apply List.ext_getElem
    · simp [List.cyclicPermutations_rotate]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_cyclicPermutations,List.getElem_cyclicPermutations,
        List.rotate_rotate,List.rotate_rotate,Nat.add_comm]
  rw [eq,List.cyclicPermutations_rotate]
  exact List.rotate_perm _ _

private theorem turn {u : Word} (h : u ≠ []) :
    last u :: u.dropLast = u.rotate (u.length-1) := by
  have rot := List.rotate_append_length_eq u.dropLast [u.getLast h]
  rw [List.dropLast_append_getLast,List.length_dropLast] at rot
  simpa [last,List.getLast?_eq_some_getLast h] using rot.symm

private theorem row_perm (ne : w ≠ []) (ok : Ordered w.cyclicPermutations xs) :
    ((keys (xs.map last)).map (row xs)).Perm w.cyclicPermutations := by
  have eq : (keys (xs.map last)).map (row xs) = xs.map (·.rotate (w.length-1)) := by
    apply List.ext_getElem
    · simp [keys]
    · intro i _ hi
      have lt : i < xs.length := by simpa using hi
      have len := List.length_mem_cyclicPermutations w (ok.1.subset (List.getElem_mem lt))
      have nonempty : xs[i] ≠ [] := by
        intro e
        rw [e,List.length_nil] at len
        exact ne (List.length_eq_zero_iff.mp len.symm)
      simp only [keys,List.getElem_map,List.getElem_zipIdx,row,ofLex_toLex,Nat.zero_add,
        List.getElem?_eq_getElem lt,Option.getD_some]
      rw [turn nonempty,len]
  rw [eq]
  exact (ok.1.map _).trans (rotate_all w _)

private theorem bounded {e : Entry} (h : e ∈ keys (xs.map last)) : (ofLex e).2 < xs.length := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  simp [keys] at hi
  simp [keys,List.getElem_zipIdx,hi]

theorem rows (ne : w ≠ []) (ok : Ordered w.cyclicPermutations xs) :
    ((mergeSort (keys (xs.map last))).value.map (row xs)) = xs := by
  obtain ⟨perm,asc⟩ := (mergeSort_spec (keys (xs.map last))).2
  refine Ordered.unique (l:=w.cyclicPermutations) ⟨(perm.map _).trans (row_perm ne ok),?_⟩ ok
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ asc)
  intro a b ha hb le
  have ia := bounded (perm.subset ha)
  have ib := bounded (perm.subset hb)
  simp only [row,List.getElem?_eq_getElem ia,List.getElem?_eq_getElem ib,Option.getD_some]
  rcases Prod.Lex.le_iff.mp le with lt | ⟨eq,h⟩
  · exact le_of_lt (List.Lex.rel lt)
  rw [eq]
  apply List.cons_le_cons
  rw [List.dropLast_eq_take,List.dropLast_eq_take,
    List.length_mem_cyclicPermutations w (ok.1.subset (List.getElem_mem ia)),
    List.length_mem_cyclicPermutations w (ok.1.subset (List.getElem_mem ib))]
  apply WordOrder.take_mono
  rcases lt_or_eq_of_le h with lt | eq
  · exact List.pairwise_iff_getElem.mp ok.2 _ _ _ _ lt
  · simp [eq]


theorem follow_spec (ne : w ≠ []) (ok : Ordered w.cyclicPermutations xs)
    (n : ℕ) (hn : n ≤ w.length) (i : ℕ) (hi : i < xs.length) :
    let a := (mergeSort (keys (xs.map last))).value
    (follow a.toArray n i).value = xs[i].take n := by
  let a := (mergeSort (keys (xs.map last))).value
  have eq : a.map (row xs) = xs := rows ne ok
  have len : a.length = xs.length := by simpa using congrArg List.length eq
  induction n generalizing i with
  | zero => simp [follow,Measured.pure]
  | succ n ih =>
    have lt : i < a.length := hi.trans_eq len.symm
    let e := a[i]
    have key := (mergeSort_spec (keys (xs.map last))).2.1.subset (List.getElem_mem lt)
    have j : (ofLex e).2 < xs.length := bounded key
    have get := congrArg (·[i]?) eq
    rw [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi,
      Option.map_some,Option.some.injEq] at get
    change row xs e = xs[i] at get
    rw [row,List.getElem?_eq_getElem j] at get
    have size := List.length_mem_cyclicPermutations w (ok.1.subset (List.getElem_mem j))
    change (follow a.toArray (n+1) i).value = _
    rw [follow,List.getElem?_toArray,List.getElem?_eq_getElem lt]
    change (ofLex e).1 :: (follow a.toArray n (ofLex e).2).value = _
    rw [ih (by omega) _ j,← get]
    simp [List.dropLast_eq_take,List.take_take,size,min_eq_left (show n ≤ w.length-1 by omega)]

/-- Starting at any row reconstructs that rotation. -/
theorem inverse_spec (ne : w ≠ []) (ok : Ordered w.cyclicPermutations xs)
    (i : ℕ) (hi : i < xs.length) :
    (inverse (xs.map last) i).value = xs[i] := by
  have eq := follow_spec ne ok w.length le_rfl i hi
  have len := ok.1.length_eq.trans (List.length_cyclicPermutations_of_ne_nil w ne)
  have size := List.length_mem_cyclicPermutations w (ok.1.subset (List.getElem_mem hi))
  simp only [inverse,List.length_map,len,eq,List.take_of_length_le size.le]

def transform (w : Word) : Word × ℕ :=
  if w = [] then ([],0) else
    let a := (mergeSort w.cyclicPermutations).value
    (a.map last, a.idxOf w)

theorem roundtrip (w : Word) :
    (inverse (transform w).1 (transform w).2).value = w := by
  by_cases ne : w = []
  · subst w; rfl
  have ok := (mergeSort_spec w.cyclicPermutations).2
  have hi := List.idxOf_lt_length_iff.mpr (ok.1.symm.subset (List.mem_cyclicPermutations_self w))
  simp only [transform,ite_eq_right ne]
  exact (inverse_spec ne ok _ hi).trans (List.getElem_idxOf hi)


/-- Zero is a unique terminator. The marked rotation starts at zero. -/
def unmark (column : Word) := (inverse column 0).value.tail

private theorem first_le (marker : 0 ∉ w) {v : Word}
    (mem : v ∈ (0::w).cyclicPermutations) : 0::w ≤ v := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [List.getElem_cyclicPermutations]
  rw [List.length_cyclicPermutations_cons] at hk
  cases k with
  | zero => simp
  | succ k =>
    have lt : k < w.length := by omega
    have pos : 0 < w[k] :=
      Nat.pos_of_ne_zero (by intro e; exact marker (e ▸ List.getElem_mem lt))
    have rot : 0 < ((0::w).rotate (k+1)).length := by simp
    have fst := List.getElem_rotate (0::w) (k+1) 0 rot
    simp only [Nat.zero_add,List.length_cons,Nat.mod_eq_of_lt hk,List.getElem_cons_succ] at fst
    suffices ∀ (v : Word) (h : 0 < v.length), v[0] = w[k] → 0::w ≤ v from this _ rot fst
    rintro (_ | ⟨x,xs⟩) h hx
    · simp at h
    rw [List.getElem_cons_zero] at hx
    exact le_of_lt (List.Lex.rel (pos.trans_eq hx.symm))

theorem unmark_spec (marker : 0 ∉ w) : unmark (transform (0::w)).1 = w := by
  let a := (mergeSort (0::w).cyclicPermutations).value
  have ok : Ordered (0::w).cyclicPermutations a := (mergeSort_spec _).2
  have ix := List.idxOf_lt_length_iff.mpr (ok.1.symm.subset
    (List.mem_cyclicPermutations_self (0::w)))
  have lt : 0 < a.length := by omega
  have head : a[0] = (0::w) := by
    refine le_antisymm ?_ (first_le marker (ok.1.subset (List.getElem_mem lt)))
    have found := List.getElem_idxOf ix
    by_cases eq : a.idxOf (0::w) = 0
    · simpa [eq] using found.le
    exact (List.pairwise_iff_getElem.mp ok.2 _ _ lt ix (by omega)).trans_eq found
  change (inverse (a.map last) 0).value.tail = w
  rw [inverse_spec (by simp : (0::w) ≠ []) ok _ lt,head]
  rfl

end AlgorithmAnalysis.BurrowsWheeler
