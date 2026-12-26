module
public import AlgorithmAnalysis.Sequences.Ordering
public import AlgorithmAnalysis.DataStructures.Leftist

/-! Heapsort by repeated insertion and extraction, with the same output as mergesort. -/

@[expose] public section

namespace AlgorithmAnalysis.Leftist.Heap
open AlgorithmAnalysis.Ordering
variable {α : Type} [LinearOrder α]

def sort (l : List α) := (load l).bind (drain l.length)

theorem sort_bound (l : List α) :
    (sort l).Ensures (3 * l.length * Nat.log 2 (l.length+1)) (Ordered l) := by
  have h : (load l).Ensures (l.length * Nat.log 2 (l.length+1))
      (fun h => h.Valid ∧ h.keys.Perm l) := by
    simpa only [load, size, keys, Nat.zero_add, List.nil_append] using
      load_from (h := empty) (by trivial) l
  obtain ⟨cost,ok,p⟩ := h
  obtain ⟨more,sorted⟩ := drain_spec ok
  have sz := p.length_eq
  rw [keys_length] at sz
  rw [sz] at more sorted
  refine ⟨?_,sorted.perm p⟩
  simp only [sort, Measured.bind]
  rw [Nat.mul_assoc] at more ⊢
  omega

theorem sort_spec (l : List α) :
    (sort l).Ensures (l.length * (1 + 3 * Nat.log 2 (l.length+1))) (Ordered l) := by
  apply (sort_bound l).weaken _ (fun _ h => h)
  rw [Nat.mul_add,Nat.mul_comm 3,Nat.mul_assoc]
  omega

theorem sort_eq_mergeSort (l : List α) :
    (sort l).value = (Ordering.mergeSort l).value :=
  (sort_spec l).2.unique (Ordering.mergeSort_spec l).2

end AlgorithmAnalysis.Leftist.Heap
