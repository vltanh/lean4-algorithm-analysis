module
public import AlgorithmAnalysis.DataStructures.BinaryHeap
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Heapsort by array extraction

Floyd's bottom-up construction builds a min-heap. Repeated extraction
produces an ascending list. Exchanges count array swaps, including the
root-to-end swap of a singleton. The output list has separate storage.
-/

@[expose] public section
namespace AlgorithmAnalysis.BinaryHeap
open Measured AlgorithmAnalysis.Ordering
variable {α : Type} [Inhabited α] [LinearOrder α]

def drain (a : Array α) : ℕ → Measured Exchange (List α)
  | 0 => Measured.pure []
  | n+1 => (extract a).bind fun z =>
    match z.1 with
    | none => Measured.pure []
    | some x => (drain z.2 n).map (x :: ·)

def sort (xs : List α) := (build xs.toArray).bind (fun a => drain a xs.length)

theorem drain_spec {a : Array α} (ok : Valid a) (n : ℕ) (len : a.size = n) :
    (drain a n).Ensures (n * (1 + Nat.log 2 n)) (Ordered a.toList) := by
  induction n generalizing a with
  | zero =>
    have nil : a.toList = [] := List.length_eq_zero_iff.mp (by simpa only [Array.length_toList])
    rw [nil]
    exact ⟨Nat.zero_le _, .refl _, .nil⟩
  | succ n ih =>
    obtain ⟨head,valid,perm,low,c⟩ := extract_spec ok (by omega)
    have size := perm.length_eq
    simp only [Array.length_toList, List.length_cons] at size
    obtain ⟨b,sorted⟩ := ih valid (by omega)
    simp only [drain, Measured.bind, head, Measured.map, Ensures]
    refine ⟨?_,(sorted.cons (x := key a 0)
      (fun y hy => low _ (perm.subset (List.mem_cons_of_mem _ hy)))).perm perm⟩
    rw [len, Nat.add_sub_cancel] at c
    have le := Nat.log_mono_right (b := 2) (show n ≤ n+1 by omega)
    have sum := Nat.add_le_add c b
    rw [Nat.add_comm (1 + _), ← Nat.succ_mul] at sum
    exact sum.trans (Nat.mul_le_mul_left _ (by omega))

theorem sort_spec (xs : List α) :
    (sort xs).Ensures (xs.length - RankCarry.pop xs.length +
      xs.length * (1 + Nat.log 2 xs.length)) (Ordered xs) := by
  obtain ⟨perm,valid,c⟩ := build_spec xs.toArray
  obtain ⟨b,sorted⟩ := drain_spec valid xs.length (by simp [perm.size_eq])
  rw [List.size_toArray] at c
  exact ⟨Nat.add_le_add c b,sorted.perm (by simpa using perm.toList)⟩

theorem agrees (xs : List α) : (sort xs).value = (mergeSort xs).value :=
  (sort_spec xs).2.unique (mergeSort_spec xs).2

end AlgorithmAnalysis.BinaryHeap
