module
public import AlgorithmAnalysis.Core.Choice
public import AlgorithmAnalysis.Sequences.Ordering
public import AlgorithmAnalysis.Sequences.Boundary

/-!
# Frequencies for a batch of queries

Compare scanning for each key with sorting once and locating each range
by bisection. Both routines count key comparisons. The selection rule uses
the list lengths and proven upper bounds. The cost excludes the lengths,
budget calculation, allocation and conversion of the sorted list to a vector.
-/

@[expose] public section
namespace AlgorithmAnalysis.Frequency
open AlgorithmAnalysis.Ordering
variable {α : Type}

section
variable [BEq α]

def scan (key : α) : List α → Measured Compare Nat
  | [] => pure 0
  | x::xs => do
    let hit ← Measured.tick Compare (x == key)
    let n ← scan key xs
    return if hit then n+1 else n

theorem scan_exact (key : α) (xs : List α) :
    (scan key xs).value = xs.count key ∧ (scan key xs).cost = xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp [scan, List.count_cons, ih.1, ih.2, Nat.add_comm]
    split <;> simp_all

def linear (xs qs : List α) :=
  Measured.batch (fun x => scan x xs) qs

theorem linear_exact (xs qs : List α) :
    (linear xs qs).value = qs.map (fun x => xs.count x) ∧
    (linear xs qs).cost = qs.length * xs.length := by
  have h := Measured.batch_exact (fun x => scan x xs) qs
  have total : (qs.map fun _ => xs.length).sum = qs.length * xs.length := by
    clear h
    induction qs with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simpa [linear, (scan_exact _ xs).1, (scan_exact _ xs).2, total] using h

end

variable [LinearOrder α]

def vector (xs : List α) : Vector α xs.length := ⟨xs.toArray, by simp⟩

omit [LinearOrder α] in
theorem vector_list (xs : List α) : (vector xs).toList = xs := by
  simp [vector]

theorem vector_mono {xs : List α} (h : xs.Pairwise (· ≤ ·)) :
    Monotone (vector xs).get := by
  intro i j le
  rcases eq_or_lt_of_le le with rfl | lt
  · exact le_rfl
  have ij := List.pairwise_iff_getElem.mp h i j i.isLt j.isLt lt
  change (vector xs)[i.val] ≤ (vector xs)[j.val]
  simpa [vector] using ij

/-- The difference between the two boundaries is the multiplicity. -/
def query {n : ℕ} (v : Vector α n) (key : α) :=
  ((Boundary.locate v key).map (fun r => r.2 - r.1)).reprice Compare 1

def queryBudget (n : ℕ) := 2 * Nat.clog 2 (n+1)

theorem query_spec {xs ys : List α} (order : Ordered xs ys) (key : α) :
    (query (vector ys) key).Ensures (queryBudget xs.length) (fun v => v = xs.count key) := by
  have h := vector_mono order.2
  have q := Boundary.locate_count (vector ys) h key
  rw [← Vector.count_toList, vector_list, order.1.count_eq] at q
  refine ⟨?_, q⟩
  simpa [query, Measured.reprice, Measured.map, queryBudget, order.1.length_eq]
    using (Boundary.locate_spec (vector ys) h key).1

def sortBudget (n : ℕ) := n * Nat.clog 2 n + 1 - 2 ^ Nat.clog 2 n

def indexBudget (n q : ℕ) := sortBudget n + q * queryBudget n

def indexed (xs qs : List α) : Measured Compare (List ℕ) := do
  let ordered ← mergeSort xs
  let v := vector ordered
  Measured.batch (query v) qs

theorem indexed_spec (xs qs : List α) :
    (indexed xs qs).Ensures (indexBudget xs.length qs.length)
      (fun ys => ys = qs.map (fun x => xs.count x)) := by
  have first : (mergeSort xs).Ensures (sortBudget xs.length) (Ordered xs) := by
    refine ⟨?_, (mergeSort_spec xs).2⟩
    unfold sortBudget
    have := mergeSort_comparisons xs
    omega
  apply first.bind (fun ys => Measured.batch (query (vector ys)) qs)
  intro ys h
  exact Measured.batch_uniform _ _ _ (query_spec h) _

theorem cheaper_index (xs qs : List α)
    (h : indexBudget xs.length qs.length < qs.length * xs.length) :
    (indexed xs qs).value = (linear xs qs).value ∧
    (indexed xs qs).cost < (linear xs qs).cost := by
  obtain ⟨cost, result⟩ := indexed_spec xs qs
  obtain ⟨value, exactCost⟩ := linear_exact xs qs
  exact ⟨result.trans value.symm, by omega⟩

def adaptive (xs qs : List α) :=
  Measured.cheaper (qs.length * xs.length) (indexBudget xs.length qs.length)
    (fun _ => linear xs qs) (fun _ => indexed xs qs)

theorem adaptive_spec (xs qs : List α) :
    (adaptive xs qs).Ensures (min (qs.length * xs.length) (indexBudget xs.length qs.length))
      (fun ys => ys = qs.map (fun x => xs.count x)) :=
  Measured.cheaper_spec (left := fun _ => linear xs qs) (right := fun _ => indexed xs qs)
    ⟨(linear_exact xs qs).2.le,(linear_exact xs qs).1⟩ (indexed_spec xs qs)

end AlgorithmAnalysis.Frequency
