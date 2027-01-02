module
public import AlgorithmAnalysis.Advanced.PrefixOrder
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Sequences.Frequency
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Lex

/-!
# Comparing substrings by starting position

The empty suffix has rank zero. Sorting compares whole suffixes. Kasai's
pass counts symbol tests separately, and the sparse table counts minima.
The inverse array uses the suffix length as its key, so the scan needs
no dictionary search on words.
-/
@[expose] public section
namespace AlgorithmAnalysis.SuffixTable
open Kasai

structure Order where
  words : Array Word
  inverse : Array ℕ

def Order.word (r : Order) (i : ℕ) : Word := r.words[i]?.getD []
def Order.rank (r : Order) (len : ℕ) := r.inverse[len]?.getD 0
def Order.previous (r : Order) (s : Word) := r.word (r.rank s.length - 1)

structure Sorted (w : Word) (r : Order) : Prop where
  strict : ∀ i j, i < j → j ≤ w.length → r.word i < r.word j
  suffix : ∀ i, i ≤ w.length → r.word i <:+ w
  inverse : ∀ i, i ≤ w.length → r.rank (r.word i).length = i
  complete : ∀ s, s <:+ w → ∃ i ≤ w.length, r.word i = s

def scatter (n : ℕ) : ℕ → List Word → Array ℕ
  | _, [] => Array.replicate (n+1) 0
  | i, s::ss => (scatter n (i+1) ss).setIfInBounds s.length i

theorem size_scatter (n i : ℕ) (ss : List Word) :
    (scatter n i ss).size = n+1 := by
  induction ss generalizing i <;> simp_all [scatter]

theorem slot (n i : ℕ) (ss : List Word)
    (distinct : ss.Pairwise fun a b => a.length ≠ b.length)
    (small : ∀ s ∈ ss, s.length ≤ n) (k : ℕ) (hk : k < ss.length) :
    (scatter n i ss)[ss[k].length]? = some (i+k) := by
  induction ss generalizing i k with
  | nil => simp at hk
  | cons s ss ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp distinct
    cases k with
    | zero =>
      have le := small s List.mem_cons_self
      simp [scatter,Array.getElem?_setIfInBounds,size_scatter]
      omega
    | succ k =>
      have h : k < ss.length := Nat.lt_of_succ_lt_succ hk
      have ne := fresh _ (List.getElem_mem h)
      rw [scatter,List.getElem_cons_succ,Array.getElem?_setIfInBounds,ite_eq_right ne,
        ih (i+1) tail (fun x hx => small x (by simp [hx])) k h]
      congr 1
      omega

private theorem unique (w : Word) : w.tails.Nodup := by
  induction w with
  | nil => simp [List.tails]
  | cons x xs ih =>
    rw [List.tails,List.nodup_cons]
    refine ⟨fun mem => ?_,ih⟩
    have := ((List.mem_tails _ _).mp mem).length_le
    simp at this

def sort (w : Word) :=
  (Ordering.mergeSort w.tails).map fun xs => Order.mk xs.toArray (scatter w.length 0 xs)

theorem sort_spec (w : Word) :
    Sorted w (sort w).value ∧ (sort w).cost ≤ Frequency.sortBudget (w.length+1) := by
  obtain ⟨perm,ordered⟩ := (Ordering.mergeSort_spec w.tails).2
  let xs := (Ordering.mergeSort w.tails).value
  have len : xs.length = w.length+1 := perm.length_eq.trans (List.length_tails _)
  have sfx (x : Word) : x ∈ xs ↔ x <:+ w := perm.mem_iff.trans (List.mem_tails _ _)
  have strict : xs.Pairwise (· < ·) :=
    (ordered.and (List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr (unique w)))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have atRank (i : ℕ) (hi : i ≤ w.length) :
      (sort w).value.word i = xs[i]'(by omega) := by
    simp only [Order.word,sort,Measured.map,List.getElem?_toArray]
    rw [List.getElem?_eq_getElem (by change i < xs.length; omega)]
    rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j ij hj
    rw [atRank _ (by omega), atRank _ hj]
    exact List.pairwise_iff_getElem.mp strict _ _ _ _ ij
  · intro i hi
    rw [atRank i hi]
    exact (sfx _).mp (List.getElem_mem _)
  · intro i hi
    have sizes : xs.Pairwise (fun a b => a.length ≠ b.length) := by
      refine List.Pairwise.imp_of_mem ?_ strict
      intro x y hx hy lt eq
      have a := List.suffix_iff_eq_drop.mp ((sfx x).mp hx)
      have b := List.suffix_iff_eq_drop.mp ((sfx y).mp hy)
      rw [eq] at a
      exact lt.ne (a.trans b.symm)
    have h := slot w.length 0 xs sizes (fun x hx => ((sfx _).mp hx).length_le) i (by omega)
    rw [atRank i hi]
    change (scatter w.length 0 xs)[xs[i].length]?.getD 0 = i
    rw [h]
    simp
  · intro s hs
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ((sfx s).mpr hs)
    exact ⟨i,by omega,(atRank i (by omega)).trans e⟩
  · have h := Ordering.mergeSort_comparisons w.tails
    rw [List.length_tails] at h
    unfold Frequency.sortBudget
    exact Nat.le_sub_of_add_le h

variable {w : Word} {r : Order}

theorem Sorted.mono (ok : Sorted w r) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ w.length) :
    r.word i ≤ r.word j := by
  rcases ij.eq_or_lt with rfl|h
  · exact le_rfl
  exact (ok.strict _ _ h hj).le

theorem Sorted.at_rank (ok : Sorted w r) {s : Word} (hs : s <:+ w) :
    r.rank s.length ≤ w.length ∧ r.word (r.rank s.length) = s := by
  obtain ⟨i,hi,rfl⟩ := ok.complete s hs
  rw [ok.inverse _ hi]
  exact ⟨hi,rfl⟩

theorem Sorted.first (ok : Sorted w r) : r.word 0 = [] := by
  obtain ⟨i,hi,e⟩ := ok.complete [] List.nil_suffix
  exact List.le_nil.mp (not_lt.mpr ((ok.mono (Nat.zero_le _) hi).trans_eq e))

theorem Sorted.kasai (ok : Sorted w r) : Kasai.Index w r.previous := by
  intro s hs
  obtain ⟨hi,eq⟩ := ok.at_rank hs
  let i := r.rank s.length
  have h : i-1 ≤ w.length := (Nat.sub_le _ _).trans hi
  refine ⟨ok.suffix _ h,?_,not_lt.mpr ((ok.mono (Nat.sub_le i 1) hi).trans_eq eq),?_⟩
  · by_cases e : i = 0
    · left
      exact eq.symm.trans ((congrArg r.word e).trans ok.first)
    · right
      exact (ok.strict (i-1) i (by omega) hi).trans_eq eq
  · intro a ha lt
    obtain ⟨j,hj,rfl⟩ := ok.complete a ha
    have ji : j < i := lt_of_not_ge fun ge => lt.not_ge (eq.ge.trans (ok.mono ge hj))
    exact not_lt.mpr (ok.mono (show j ≤ i - 1 by omega) h)

theorem answer_at (p : Word → Word) (w : Word) (i : ℕ) (hi : i < w.length) :
    (Kasai.answer p w)[i]? = some (lcp (p (w.drop i)) (w.drop i)) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Kasai.answer,List.getElem?_cons_succ,List.drop_succ_cons]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- Put the LCP from the higher rank of each adjacent pair in its gap. -/
def gaps (w : Word) (r : Order) (a : Array ℕ) :=
  Array.ofFn fun i : Fin w.length => a[w.length-(r.word (i.val+1)).length]?.getD 0

theorem Sorted.adjacent (ok : Sorted w r) :
    PrefixOrder.Adjacent r.word (gaps w r (scan r.previous w 0).1.toArray) := by
  rw [(Kasai.linear ok.kasai).1]
  constructor
  · intro i j hij hj
    simp only [gaps,Array.size_ofFn] at hj
    exact not_lt.mpr (ok.mono hij hj)
  · intro i hi
    have h : i+1 ≤ w.length := by simp only [gaps,Array.size_ofFn] at hi; exact hi
    have hs := ok.suffix _ h
    have positive : 0 < (r.word (i+1)).length := by
      have lt := ok.strict i (i+1) (Nat.lt_succ_self _) h
      by_contra! bad
      rw [List.length_eq_zero_iff.mp (by omega : (r.word (i+1)).length = 0)] at lt
      exact List.not_lt_nil _ lt
    simp only [gaps,Array.getElem_ofFn,List.getElem?_toArray]
    rw [answer_at _ _ _ (by omega)]
    simp only [Option.getD_some]
    rw [← List.suffix_iff_eq_drop.mp hs,Order.previous,ok.inverse _ h,Nat.add_sub_cancel]

inductive Event | suffix | symbol | minimum
  deriving DecidableEq, Repr

structure Index where
  size : ℕ
  order : Order
  table : SparseTable.Table (min : ℕ → ℕ → ℕ)

def build (w : Word) : Joint Event Index :=
  let xs := sort w
  let z := scan xs.value.previous w 0
  let t := SparseTable.build min (gaps w xs.value z.1.toArray)
  ⟨⟨w.length,xs.value,t.value⟩, fun
    | .suffix => xs.cost
    | .symbol => z.2
    | .minimum => t.cost⟩

structure Valid (w : Word) (idx : Index) : Prop where
  size : idx.size = w.length
  order : Sorted w idx.order
  minima : ∃ a, a.size = w.length ∧ PrefixOrder.Adjacent idx.order.word a ∧
      SparseTable.Represents min idx.table a

theorem build_spec (w : Word) :
    let z := build w
    let n := w.length
    Valid w z.value ∧ z.cost .suffix ≤ Frequency.sortBudget (n+1) ∧
    z.cost .symbol ≤ 2*n ∧
    z.cost .minimum + 2^(Nat.log 2 n+1) = Nat.log 2 n * (n+1) + 2 := by
  obtain ⟨ord,cost⟩ := sort_spec w
  let a := gaps w (sort w).value (scan (sort w).value.previous w 0).1.toArray
  have size : a.size = w.length := by simp [a,gaps]
  obtain ⟨tab,b,_⟩ := SparseTable.build_spec min a
  rw [size] at b
  exact ⟨⟨rfl,ord,a,size,ord.adjacent,tab⟩,cost,(Kasai.linear ord.kasai).2,b⟩

def Index.atOffset (idx : Index) (i : ℕ) := idx.order.rank (idx.size-i)

/-- Offsets past the end denote the empty suffix. Lengths clip to the available text. -/
def compare (idx : Index) (i j m n : ℕ) :=
  PrefixOrder.compareLE idx.table (idx.atOffset i) (idx.atOffset j)
    (min m (idx.size-i)) (min n (idx.size-j))

theorem Valid.offset {idx : Index} (ok : Valid w idx) (i : ℕ) :
    idx.atOffset i ≤ w.length ∧ idx.order.word (idx.atOffset i) = w.drop i := by
  simpa only [Index.atOffset,ok.size,List.length_drop] using
    ok.order.at_rank (List.drop_suffix i w)

theorem Valid.compare_spec {idx : Index} (ok : Valid w idx) (i j m n : ℕ) :
    let a := idx.atOffset i
    let b := idx.atOffset j
    let u := min m (w.length-i)
    let v := min n (w.length-j)
    ((compare idx i j m n).value = true ↔ (w.drop i).take m ≤ (w.drop j).take n) ∧
    (compare idx i j m n).cost = if a < b ∧ v < u ∨ b < a ∧ u ≤ v then 1 else 0 := by
  obtain ⟨a,size,adj,tab⟩ := ok.minima
  obtain ⟨li,ei⟩ := ok.offset i
  obtain ⟨lj,ej⟩ := ok.offset j
  have c := adj.compare_spec tab (li.trans_eq size.symm) (lj.trans_eq size.symm)
    (min m (idx.size-i)) (min n (idx.size-j))
    (by rw [ei,List.length_drop,ok.size]; exact min_le_right _ _)
    (by rw [ej,List.length_drop,ok.size]; exact min_le_right _ _)
  rw [ei,ej,ok.size,← List.length_drop,← List.length_drop,← List.take_eq_take_min,
    ← List.take_eq_take_min] at c
  unfold compare
  rw [ok.size]
  simp only [List.length_drop] at c
  exact ⟨c.1.trans (List.not_lt.symm.trans not_lt),c.2⟩

theorem compare_text (w : Word) (i j m n : ℕ) :
    let z := compare (build w).value i j m n
    (z.value = true ↔ (w.drop i).take m ≤ (w.drop j).take n) ∧ z.cost ≤ 1 := by
  obtain ⟨v,c⟩ := (build_spec w).1.compare_spec i j m n
  exact ⟨v,by rw [c]; split <;> omega⟩

end AlgorithmAnalysis.SuffixTable
