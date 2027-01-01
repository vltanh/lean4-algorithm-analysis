module
public import AlgorithmAnalysis.Sequences.Radix
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Counting sort and bucket sort

Counting sort stores multiplicities of finite keys in a vector. Bucket sort
accepts any monotone bucket assignment, then orders each bucket by insertion.
Its comparison budget depends on the actual distribution of keys.
-/

@[expose] public section
namespace AlgorithmAnalysis.Distribution
open Measured AlgorithmAnalysis.Ordering
variable {r : ℕ}

inductive Event where | zero | increment | inspect | emit

def histogram : List (Fin r) → Measured Event (Vector ℕ r)
  | [] => ⟨Vector.replicate r 0, r⟩
  | i :: xs => (histogram xs).bind fun v =>
    tick Event (v.set i.val (v[i.val] + 1))

theorem histogram_spec (xs : List (Fin r)) :
    (histogram xs).cost = r + xs.length ∧
    ∀ i : Fin r, (histogram xs).value[i.val] = (xs.filter (· == i)).length := by
  induction xs with
  | nil => simp [histogram]
  | cons j xs ih =>
    refine ⟨by simp [histogram, Measured.bind, tick, ih.1, Nat.add_assoc], ?_⟩
    intro i
    change ((histogram xs).value.set j.val ((histogram xs).value[j.val] + 1))[i.val] = _
    simp only [Vector.getElem_set, ih.2]
    by_cases e : j = i
    · subst j
      simp
    · simp [e, show j.val ≠ i.val from fun h => e (Fin.ext h)]

def emit (counts : Vector ℕ r) : List (Fin r) → Measured Event (List (Fin r))
  | [] => Measured.pure []
  | i :: ids =>
    let k := counts[i.val]
    (pay Event (k+1)).bind fun _ =>
      (emit counts ids).map (List.replicate k i ++ ·)

theorem emit_spec (counts : Vector ℕ r) (ids : List (Fin r)) :
    (emit counts ids).value = (ids.map fun i => List.replicate counts[i.val] i).flatten ∧
    (emit counts ids).cost = ids.length + (emit counts ids).value.length := by
  induction ids with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ids ih =>
    simp [emit, Measured.bind, pay, Measured.map, ih.2, ih.1]
    omega

def countingSort (xs : List (Fin r)) :=
  (histogram xs).bind fun counts => emit counts (List.finRange r)

theorem countingSort_spec (xs : List (Fin r)) :
    Ordered xs (countingSort xs).value ∧ (countingSort xs).cost = 2 * (r + xs.length) := by
  obtain ⟨c,counts⟩ := histogram_spec xs
  obtain ⟨v,b⟩ := emit_spec (histogram xs).value (List.finRange r)
  have same : (countingSort xs).value = (Radix.distribute id xs).value := by
    simp only [countingSort, Measured.bind, v, Radix.distribute]
    rw [List.finRange, List.map_ofFn]
    congr 2
    funext i
    simp only [(Radix.scatter_spec id xs).2, Function.comp_apply, id_eq, counts]
    exact (List.eq_replicate_iff.mpr ⟨rfl,fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2⟩).symm
  obtain ⟨_,perm,ordered,_⟩ := Radix.distribute_spec id xs
  refine ⟨same.symm ▸ (show Ordered xs (Radix.distribute id xs).value from ⟨perm,ordered⟩), ?_⟩
  simp only [countingSort, Measured.bind, c, b, List.length_finRange]
  change r + xs.length + (r + (countingSort xs).value.length) = _
  rw [same, perm.length_eq]
  omega

variable {α : Type} [LinearOrder α]

inductive Work where | scatter | bucket | comparison

def gather (b : Fin r → List α) : List (Fin r) → Measured Work (List α)
  | [] => Measured.pure []
  | i :: ids => (pay Work 1).bind fun _ =>
      ((insertion (b i)).reprice Work 1).bind fun ys =>
        (gather b ids).map (ys ++ ·)

def localBudget (b : Fin r → List α) (ids : List (Fin r)) :=
  (ids.map fun i => pairs (b i).length).sum

theorem gather_spec {key : α → Fin r} (mono : Monotone key)
    (b : Fin r → List α) (ok : ∀ i, ∀ x ∈ b i, key x = i)
    {ids : List (Fin r)} (inc : ids.Pairwise (· < ·)) :
    (gather b ids).Ensures (ids.length + localBudget b ids) (Ordered (ids.map b).flatten) := by
  induction ids with
  | nil => exact ⟨le_rfl, .refl _, .nil⟩
  | cons i ids ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp inc
    obtain ⟨c, p, s⟩ := ih rest
    obtain ⟨cost,perm,sorted⟩ := insertion_spec (b i)
    simp only [gather, Measured.bind, Measured.map, pay, reprice, Nat.one_mul, List.map_cons,
      List.flatten_cons]
    refine ⟨?_, perm.append p, List.pairwise_append.mpr ⟨sorted,s,?_⟩⟩
    · simp only [localBudget, List.map_cons, List.sum_cons, List.length_cons] at c ⊢
      omega
    intro x hx y hy
    obtain ⟨bucket,mem,elem⟩ := List.mem_flatten.mp (p.subset hy)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    by_contra h
    have bad := mono (le_of_not_ge h)
    rw [ok i x (perm.subset hx), ok j y elem] at bad
    exact (first _ hj).not_ge bad

def bucketSort (key : α → Fin r) (xs : List α) : Measured Work (List α) :=
  ((Radix.scatter key xs).reprice Work 1).bind fun b => gather b (List.finRange r)

theorem bucketSort_spec {key : α → Fin r} (mono : Monotone key) (xs : List α) :
    (bucketSort key xs).Ensures
      (xs.length + r + localBudget (fun i => xs.filter (fun x => key x == i)) (List.finRange r))
      (Ordered xs) := by
  obtain ⟨c,eq⟩ := Radix.scatter_spec key xs
  have keys : ∀ i, ∀ x ∈ (Radix.scatter key xs).value i, key x = i := by
    intro i x h
    rw [eq] at h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  obtain ⟨cost, ordered⟩ := gather_spec mono _ keys (List.pairwise_lt_finRange r)
  have perm := (Radix.distribute_spec key xs).2.1
  have v : (List.finRange r).map (Radix.scatter key xs).value =
      List.ofFn (Radix.scatter key xs).value := by rw [List.finRange, List.map_ofFn]; rfl
  rw [v] at ordered
  refine ⟨?_, ordered.perm perm⟩
  simp only [bucketSort, Measured.bind, reprice, c, Nat.one_mul, Nat.add_assoc]
  apply Nat.add_le_add_left
  simpa [funext eq] using cost

end AlgorithmAnalysis.Distribution
