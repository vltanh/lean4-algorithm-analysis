module
public import AlgorithmAnalysis.DataStructures.SegmentTree
public import Mathlib.Data.Nat.Log

/-!
# Range products on lists of arbitrary length

The index pads to a power of two using the identity. Queries clip to
the input length and out-of-range replacements leave the index alone.
The charge counts monoid products. Encoding leaves and converting the
input to an array are separate operations.
-/

@[expose] public section
namespace AlgorithmAnalysis

structure RangeIndex (α : Type) where
  size : ℕ
  height : ℕ
  tree : SegmentTree.Tree α

namespace RangeIndex
open SegmentTree
variable {α β : Type} [Monoid α]

def Represents (t : RangeIndex α) (xs : List α) :=
  t.size = xs.length ∧ t.height = Nat.clog 2 xs.length ∧
    Valid t.height t.tree ∧ (values t.tree).take t.size = xs

def build (xs : List α) : Measured Event (RangeIndex α) :=
  let data := xs.toArray
  let h := Nat.clog 2 data.size
  (fun t => ⟨data.size, h, t⟩) <$> SegmentTree.build (fun i => data[i]?.getD 1) h 0

def query (t : RangeIndex α) (i j : ℕ) : Measured Event α :=
  SegmentTree.query t.height t.tree i (min j t.size)

def set (t : RangeIndex α) (i : ℕ) (a : α) : Measured Event (RangeIndex α) :=
  if i < t.size then
    (fun u => {t with tree := u}) <$> SegmentTree.set a t.height t.tree i
  else pure t

theorem build_spec (xs : List α) :
    (build xs).value.Represents xs ∧ (build xs).cost = 2 ^ Nat.clog 2 xs.length - 1 := by
  let h := Nat.clog 2 xs.length
  obtain ⟨ok,eq,cost⟩ := SegmentTree.build_spec (fun i => xs.toArray[i]?.getD 1) h 0
  simp only [build,List.size_toArray,Measured.fmap_value,Measured.fmap_cost,Represents]
  refine ⟨⟨trivial,trivial,ok,?_⟩,cost⟩
  rw [eq]
  have hpow : xs.length ≤ 2 ^ h := Nat.le_pow_clog (by decide) _
  apply List.ext_getElem
  · simp [h,min_eq_left hpow]
  · intro i _ hi
    simp [List.getElem?_eq_getElem hi]

variable {t : RangeIndex α} {xs : List α}

theorem Represents.query_spec (ok : t.Represents xs) (i j : ℕ) :
    (t.query i j).value = ((xs.take j).drop i).prod ∧
    (t.query i j).cost ≤ 2 * Nat.clog 2 xs.length - 1 := by
  obtain ⟨_,height,valid,entries⟩ := ok
  obtain ⟨eq,cost⟩ := SegmentTree.query_spec _ _ valid i (min j t.size)
  refine ⟨eq.trans ?_,height ▸ cost⟩
  rw [← entries, List.take_take]

theorem Represents.set_spec (ok : t.Represents xs) (i : ℕ) (a : α) :
    (t.set i a).value.Represents (xs.set i a) ∧
    (t.set i a).cost = if i < xs.length then Nat.clog 2 xs.length else 0 := by
  obtain ⟨size,height,valid,entries⟩ := ok
  unfold set
  split
  · next hin =>
    have hi := hin.trans_eq size
    have fits : i < 2 ^ t.height := by
      rw [height]
      exact hi.trans_le (Nat.le_pow_clog (by decide) _)
    obtain ⟨new,eq,cost⟩ := SegmentTree.set_spec _ _ valid a i
    simp only [Measured.fmap_value,Measured.fmap_cost,Represents,List.length_set]
    exact ⟨⟨size,height,new,by rw [eq,List.take_set,entries]⟩,
      by rw [cost,ite_eq_left fits,ite_eq_left hi,height]⟩
  · next hout =>
    have large : xs.length ≤ i := by omega
    rw [List.set_eq_of_length_le large, ite_eq_right (not_lt.mpr large)]
    exact ⟨⟨size,height,valid,entries⟩, rfl⟩

/-- After choosing an encoding of leaves, a proof for ordinary list
products suffices to interpret all interval queries. -/
theorem read_map {ys : List β} {f : β → α} (ok : t.Represents (ys.map f))
    (i j : ℕ) :
    (t.query i j).value = (((ys.take j).drop i).map f).prod ∧
    (t.query i j).cost ≤ 2 * Nat.clog 2 ys.length - 1 := by
  simpa only [List.map_drop,List.map_take,List.length_map] using ok.query_spec i j

theorem update_map {ys : List β} {f : β → α} (ok : t.Represents (ys.map f))
    (i : ℕ) (x : β) :
    (t.set i (f x)).value.Represents ((ys.set i x).map f) ∧
    (t.set i (f x)).cost = if i < ys.length then Nat.clog 2 ys.length else 0 := by
  simpa only [List.map_set,List.length_map] using ok.set_spec i (f x)

end RangeIndex
end AlgorithmAnalysis
