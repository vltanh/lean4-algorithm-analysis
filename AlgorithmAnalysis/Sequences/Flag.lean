module
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Dutch national flag partition

The unknown block has length `k`. A key smaller than the pivot swaps with
the first equal key. A larger key swaps with the last unknown key and the
scan stays at the same position. Each step classifies a single key.
-/

@[expose] public section
namespace AlgorithmAnalysis.Flag
open Measured
variable {α : Type} [LinearOrder α]

inductive Inspection where | classify

structure Split (α : Type) where
  data : Array α
  lo : ℕ
  hi : ℕ
  deriving Repr

structure Zones (p : α) (xs : Array α) (l i k : ℕ) : Prop where
  left : l ≤ i
  right : i + k ≤ xs.size
  low : ∀ j (hj : j < xs.size), j < l → xs[j] < p
  same : ∀ j (hj : j < xs.size), l ≤ j → j < i → xs[j] = p
  high : ∀ j (hj : j < xs.size), i + k ≤ j → p < xs[j]

def scan (p : α) : ℕ → Array α → ℕ → ℕ → Measured Inspection (Split α)
  | 0, xs, l, i => Measured.pure ⟨xs,l,i⟩
  | k + 1, xs, l, i =>
    (pay Inspection 1).bind fun _ =>
      let x := xs[i]?.getD p
      if x < p then scan p k (xs.swapIfInBounds i l) (l+1) (i+1)
      else if p < x then scan p k (xs.swapIfInBounds i (i+k)) l i
      else scan p k xs l (i+1)

def partition (p : α) (xs : Array α) := scan p xs.size xs 0 0

variable {p : α} {xs : Array α} {l i k : ℕ}

omit [LinearOrder α] in
private theorem swap {j : ℕ} (hi : i < xs.size) (hj : j < xs.size) :
    xs.swapIfInBounds i j = xs.swap i j hi hj := by simp [Array.swapIfInBounds, hi, hj]

theorem Zones.putLow (z : Zones p xs l i (k+1)) (hi : i < xs.size) (hl : l < xs.size)
    (v : xs[i] < p) : Zones p (xs.swap i l hi hl) (l+1) (i+1) k := by
  obtain ⟨le, size, low, same, high⟩ := z
  refine ⟨by omega, by rw [Array.size_swap]; omega, ?_, ?_, ?_⟩
  · intro j hj h
    rw [Array.getElem_swap]
    split
    · have : l = i := by omega
      subst l
      exact v
    · split
      · exact v
      · exact low _ _ (by omega)
  · intro j hj h₁ h₂
    rw [Array.getElem_swap]
    split
    · exact same _ _ le_rfl (by omega)
    · split
      · omega
      · exact same _ _ (by omega) (by omega)
  · intro j hj h
    rw [Array.getElem_swap, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact high _ _ (by omega)

theorem Zones.putHigh (z : Zones p xs l i (k+1)) (hi : i < xs.size) (hr : i+k < xs.size)
    (v : p < xs[i]) : Zones p (xs.swap i (i+k) hi hr) l i k := by
  obtain ⟨le, size, low, same, high⟩ := z
  refine ⟨le, by rw [Array.size_swap]; omega, ?_, ?_, ?_⟩
  · intro j hj h
    rw [Array.getElem_swap, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact low _ _ h
  · intro j hj h₁ h₂
    rw [Array.getElem_swap, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact same _ _ h₁ h₂
  · intro j hj h
    rw [Array.getElem_swap]
    split
    · have : i + k = i := by omega
      simpa [this] using v
    · split
      · exact v
      · exact high _ _ (by omega)

theorem Zones.putEqual (z : Zones p xs l i (k+1)) (hi : i < xs.size)
    (v : xs[i] = p) : Zones p xs l (i+1) k := by
  obtain ⟨le, size, low, same, high⟩ := z
  refine ⟨by omega, by omega, low, ?_, fun j hj h => high _ hj (by omega)⟩
  intro j hj h₁ h₂
  by_cases e : j = i
  · subst j
    exact v
  exact same _ hj h₁ (by omega)

def Correct (p : α) (xs : Array α) (s : Split α) :=
  s.data.Perm xs ∧ Zones p s.data s.lo s.hi 0

theorem scan_spec (z : Zones p xs l i k) :
    Correct p xs (scan p k xs l i).value ∧ (scan p k xs l i).cost = k := by
  induction k generalizing l i xs with
  | zero => exact ⟨⟨.refl _, z⟩, rfl⟩
  | succ k ih =>
    have h := z.left
    have r := z.right
    have hi : i < xs.size := by omega
    have hr : i + k < xs.size := by omega
    have hl : l < xs.size := by omega
    rw [scan, Measured.bind, pay]
    by_cases low : xs[i] < p
    · have v := ih (z.putLow hi hl low)
      simp [Array.getElem?_eq_getElem hi, low, swap hi hl, Correct, v.2, Nat.add_comm 1 k]
      exact ⟨v.1.1.trans (Array.swap_perm hi hl), v.1.2⟩
    by_cases high : p < xs[i]
    · have v := ih (z.putHigh hi hr high)
      simp [Array.getElem?_eq_getElem hi, low, high, swap hi hr, Correct, v.2, Nat.add_comm 1 k]
      exact ⟨v.1.1.trans (Array.swap_perm hi hr), v.1.2⟩
    · have v := ih (z.putEqual hi (le_antisymm (le_of_not_gt high) (le_of_not_gt low)))
      simp [Array.getElem?_eq_getElem hi, low, high, v.1, v.2, Nat.add_comm 1 k]

theorem partition_spec (p : α) (xs : Array α) :
    Correct p xs (partition p xs).value ∧ (partition p xs).cost = xs.size := by
  apply scan_spec
  exact ⟨le_rfl, by simp, by simp, by simp, by simp; omega⟩

def Split.less (s : Split α) := (s.data.toList.take s.hi).take s.lo
def Split.equal (s : Split α) := (s.data.toList.take s.hi).drop s.lo
def Split.more (s : Split α) := s.data.toList.drop s.hi

theorem pieces (a : α) (ys : List α) :
    let s := (partition a ys.toArray).value
    (s.less ++ (s.equal ++ s.more)).Perm ys ∧
    (∀ x ∈ s.less, x < a) ∧ (∀ x ∈ s.equal, x = a) ∧ (∀ x ∈ s.more, a < x) := by
  let s := (partition a ys.toArray).value
  obtain ⟨⟨perm, z⟩, _⟩ := partition_spec a ys.toArray
  change Zones a s.data s.lo s.hi 0 at z
  have le := z.left
  have size := z.right
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t : (s.less ++ (s.equal ++ s.more)) = s.data.toList := by
      simp only [Split.less, Split.equal, Split.more, ← List.append_assoc,
        List.take_append_drop]
    rw [t]
    simpa using perm.toList
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    change j < s.less.length at hj
    simp [Split.less] at hj
    simpa [s, Split.less] using z.low j (by omega) (by omega)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    change j < s.equal.length at hj
    simp [Split.equal] at hj
    simpa [s, Split.equal] using z.same (s.lo+j) (by omega) (by omega) (by omega)
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    change j < s.more.length at hj
    simp [Split.more] at hj
    simpa [s, Split.more] using z.high (s.hi+j) (by omega) (by omega)

open Divide AlgorithmAnalysis.Ordering

/-- Pivot equals leave the recursion together, including duplicates. -/
def rule : Rule Inspection (List α) (List α) List.length
  | [] => Measured.pure (.done [])
  | a :: ys =>
    let parts := partition a ys.toArray
    let s := parts.value
    have len : s.less.length + (s.equal.length + s.more.length) = ys.length := by
      simpa [s, parts] using (pieces a ys).1.length_eq
    ⟨.fork s.less s.more (by simp; omega) (by simp; omega)
      (fun left right => Measured.pure (left ++ a :: (s.equal ++ right))), parts.cost⟩

def quickSort (ys : List α) := solve rule ys

theorem quickSort_spec (ys : List α) :
    (quickSort ys).Ensures (pairs ys.length) (Ordered ys) := by
  apply solve_spec rule Ordered (fun xs => pairs xs.length)
  intro xs
  cases xs with
  | nil => exact ⟨Nat.zero_le _, .refl _, .nil⟩
  | cons a xs =>
    simp only [rule, Plan.Local, Measured.pure]
    intro left right hl hr
    obtain ⟨perm,low,same,high⟩ := pieces a xs
    let s := (partition a xs.toArray).value
    have eq : ∀ x ∈ a :: s.equal, x = a := by simpa [s] using same
    refine ⟨?_, ?_, ?_⟩
    · have len := perm.length_eq
      simp only [List.length_append] at len
      rw [List.length_cons, pairs_succ, (partition_spec _ _).2, List.size_toArray, ← len,
        pairs_add, pairs_add]
      omega
    · exact List.perm_middle.trans
        (((hl.1.append ((List.Perm.refl _).append hr.1)).trans perm).cons _)
    · have mid : (a :: s.equal).Pairwise (· ≤ ·) := by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        rw [eq _ (List.getElem_mem hi), eq _ (List.getElem_mem hj)]
      have upper : ∀ y ∈ right, a < y := fun y hy => high y (hr.1.subset hy)
      change (left ++ ((a :: s.equal) ++ right)).Pairwise _
      apply List.pairwise_append.mpr
      refine ⟨hl.2, List.pairwise_append.mpr ⟨mid,hr.2,?_⟩, ?_⟩
      · intro x hx y hy
        rw [eq x hx]
        exact (upper y hy).le
      · intro x hx y hy
        have l := low x (hl.1.subset hx)
        rcases List.mem_append.mp hy with h | h
        · rw [eq y h]
          exact l.le
        · exact (l.trans (upper y h)).le

theorem uniform (a : α) (n : ℕ) :
    (quickSort (List.replicate (n+1) a)).cost = n := by
  let xs := List.replicate n a
  let s := (partition a xs.toArray).value
  obtain ⟨perm,l,_,r⟩ := pieces a xs
  have left : s.less = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have mem : x ∈ xs := perm.subset (List.mem_append_left _ hx)
    exact (l x hx).ne (List.eq_of_mem_replicate mem)
  have right : s.more = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have mem : x ∈ xs := perm.subset (List.mem_append_right _
      (List.mem_append_right _ hx))
    exact (r x hx).ne (List.eq_of_mem_replicate mem).symm
  have zero : (solve rule ([] : List α)).cost = 0 := by rw [solve]; rfl
  rw [List.replicate_succ, quickSort, solve]
  change (partition a xs.toArray).cost +
    ((solve rule s.less).cost + ((solve rule s.more).cost + 0)) = n
  rw [left, right, zero, (partition_spec _ _).2]
  simp [xs]

end AlgorithmAnalysis.Flag
