module
public import AlgorithmAnalysis.Sequences.Ordering
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Vertical coordinates for a plane sweep

Sorting the endpoint heights gives a partition into elementary spans.
An array stores the cuts. Repetition and padding by the last cut give
empty spans, so the tree can have power of two capacity.
-/

@[expose] public section
namespace AlgorithmAnalysis.SlabSweep
open Finset Measured

structure Axis where
  cut : ℕ → ℤ
  height : ℕ

def Axis.left (a : Axis) := a.cut 0
def Axis.right (a : Axis) := a.cut (2^a.height)
def Axis.has (a : Axis) (y : ℤ) := ∃ i ≤ 2^a.height, a.cut i = y

def table (ys : List ℤ) : Axis :=
  let cuts := ys.toArray
  let last := ys.getLastD 0
  ⟨fun i => cuts[i]?.getD last, Nat.clog 2 ys.length⟩

def compress (ys : List ℤ) := (Ordering.mergeSort ys).map table

variable {a : Axis} {ys : List ℤ} {u v y : ℤ} {h i : ℕ}

theorem table_get (e : i < ys.length) : (table ys).cut i = ys[i] := by
  simp only [table,List.getElem?_toArray,List.getElem?_eq_getElem e,Option.getD_some]

theorem table_pad (e : ys.length ≤ i) : (table ys).cut i = ys.getLastD 0 := by
  simp only [table,List.getElem?_toArray,List.getElem?_eq_none e,Option.getD_none]

theorem table_mono (order : ys.Pairwise (· ≤ ·)) : Monotone (table ys).cut := by
  intro i j le
  rcases lt_or_ge i ys.length with hi|hi
  · rcases lt_or_ge j ys.length with hj|hj
    · rw [table_get hi,table_get hj]
      rcases le.eq_or_lt with eq|lt
      · subst j; exact le_rfl
      · exact List.pairwise_iff_getElem.mp order i j hi hj lt
    · have valid : ys.length-1 < ys.length := by omega
      rw [table_get hi,table_pad hj,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem valid,Option.getD_some]
      rcases (show i ≤ ys.length-1 by omega).eq_or_lt with eq|lt
      · subst i; exact le_rfl
      · exact List.pairwise_iff_getElem.mp order i _ hi valid lt
  · rw [table_pad hi,table_pad (hi.trans le)]

theorem table_has (m : y ∈ ys) : (table ys).has y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨i,hi.le.trans (Nat.le_pow_clog (by decide : 1 < 2) ys.length),table_get hi⟩

theorem compress_spec (ys : List ℤ) :
    let a := (compress ys).value
    Monotone a.cut ∧ (∀ y ∈ ys, a.has y) ∧ a.height = Nat.clog 2 ys.length ∧
    (compress ys).cost ≤ ys.length * Nat.clog 2 ys.length := by
  obtain ⟨cost,perm,order⟩ := Ordering.mergeSort_spec ys
  exact ⟨table_mono order,fun _ m => table_has (perm.mem_iff.mpr m),
    congrArg (Nat.clog 2) perm.length_eq,cost⟩

theorem Axis.has.bounds (mem : a.has y) (mono : Monotone a.cut) : a.left ≤ y ∧ y ≤ a.right := by
  obtain ⟨i,hi,rfl⟩ := mem
  exact ⟨mono (Nat.zero_le i),mono hi⟩

theorem Axis.has.outside (mem : a.has y) (mono : Monotone a.cut) (i : ℕ) :
    y ≤ a.cut i ∨ a.cut (i+1) ≤ y := by
  obtain ⟨k,_,rfl⟩ := mem
  rcases le_or_gt k i with le|lt
  · exact Or.inl (mono le)
  · exact Or.inr (mono lt)

/-- A selected point in an elementary span forces the whole span into the update. -/
theorem elementary (mono : Monotone a.cut) (lo : a.has u) (hi : a.has v)
    (mem : y ∈ Ico (a.cut i) (a.cut (i+1))) (inside : u ≤ y ∧ y < v) :
    u ≤ a.cut i ∧ a.cut (i+1) ≤ v := by
  rw [mem_Ico] at mem
  have := lo.outside mono i
  have := hi.outside mono i
  omega

theorem split_index (i h : ℕ) : i + 2^(h+1) = i + 2^h + 2^h := by
  rw [pow_succ, mul_two, add_assoc]

theorem sum_split {M : Type} [AddCommMonoid M] {l m r : ℤ}
    (f : ℤ → M) (lm : l ≤ m) (mr : m ≤ r) :
    (∑ y ∈ Ico l m, f y) + (∑ y ∈ Ico m r, f y) = ∑ y ∈ Ico l r, f y := by
  rw [← Ico_union_Ico_eq_Ico lm mr, sum_union (Ico_disjoint_Ico_consecutive _ _ _)]

end AlgorithmAnalysis.SlabSweep
