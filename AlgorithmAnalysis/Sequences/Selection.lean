module
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Order statistics by selection

Quickselect follows one side of the first-pivot partition. Ranks start
at zero, so the median of a nonempty list of even length is the upper
middle key. Paired comparisons find the minimum and maximum together.
The cost unit in both algorithms is a comparison between keys.
-/

@[expose] public section
namespace AlgorithmAnalysis.Ordering
open Divide
variable {α : Type} [LinearOrder α]

def selectRule : Rule Compare (List α × ℕ) (Option α) (fun z => z.1.length)
  | ([],_) => .pure (.done none)
  | (x::l,k) =>
    let p := partition x l
    have len := (partition_spec x l).2.1.length_eq
    have hl : p.value.1.length + p.value.2.length = l.length := by simpa [p] using len
    ⟨if k < p.value.1.length then
       .recur (p.value.1,k) (by simp; omega) Measured.pure
     else if k = p.value.1.length then .done (some x)
     else .recur (p.value.2,k-p.value.1.length-1) (by simp; omega) Measured.pure, p.cost⟩

def selectK (xs : List α) (k : ℕ) := solve selectRule (xs,k)

def median (xs : List α) := selectK xs (xs.length/2)

private theorem sorted_partition (x : α) (l : List α) :
    (mergeSort (x :: l)).value =
      (mergeSort (partition x l).value.1).value ++
        x :: (mergeSort (partition x l).value.2).value := by
  rw [← (agree _).2, ← (agree _).2, ← (agree _).2]
  unfold quickSort
  rw [solve]
  rfl

theorem selectK_spec (l : List α) (k : ℕ) :
    (selectK l k).Ensures (pairs l.length) (fun a => a = (mergeSort l).value[k]?) := by
  refine solve_spec selectRule (fun z a => a = (mergeSort z.1).value[z.2]?)
    (fun z => pairs z.1.length) ?_ (l,k)
  rintro ⟨_ | ⟨x,xs⟩,i⟩
  · simp [selectRule, Measured.pure, Plan.Local, (mergeSort_spec ([] : List α)).2.1.eq_nil]
  · obtain ⟨cost, perm, _, _⟩ := partition_spec x xs
    have len := perm.length_eq
    rw [List.length_append] at len
    have size := (mergeSort_spec (partition x xs).value.1).2.1.length_eq
    simp only [selectRule, cost]
    split
    next left =>
      simp only [Plan.Local, Measured.pure]
      rintro a rfl
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, pairs_succ, ← len, pairs_add]
        omega
      · rw [sorted_partition, List.getElem?_append_left (by omega)]
    next right =>
      split
      next pivot =>
        simp only [Plan.Local, List.length_cons, pairs_succ]
        refine ⟨Nat.le_add_right _ _, ?_⟩
        rw [sorted_partition, List.getElem?_append_right (by omega), size, pivot, Nat.sub_self]
        rfl
      next after =>
        simp only [Plan.Local, Measured.pure]
        rintro a rfl
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, pairs_succ, ← len, pairs_add]
          omega
        · rw [sorted_partition, List.getElem?_append_right (by omega), size]
          generalize e : i - (partition x xs).value.1.length = j
          cases j with
          | zero => omega
          | succ j => rfl

/-- On sorted input every pivot removes a single key. The only pairs
that escape comparison are those strictly after the selected rank. -/
theorem selectK_sorted_cost (l : List α) (h : l.Pairwise (· ≤ ·)) (k : ℕ) :
    (selectK l k).cost + pairs (l.length - 1 - k) = pairs l.length := by
  refine solve_rel selectRule (fun z r => z.1.Pairwise (· ≤ ·) →
    r.cost + pairs (z.1.length - 1 - z.2) = pairs z.1.length) ?_ (l,k) h
  rintro ⟨_ | ⟨x,xs⟩,k⟩
  · intro _; simp [selectRule, Measured.pure]
  · simp only [selectRule, (partition_spec x xs).1]
    split
    next left =>
      intro _ _ sorted
      rw [partition_sorted _ _ (List.pairwise_cons.mp sorted).1] at left
      exact False.elim (Nat.not_lt_zero k left)
    next =>
      split
      next pivot =>
        intro sorted
        rw [partition_sorted _ _ (List.pairwise_cons.mp sorted).1] at pivot
        simp [pivot, pairs_succ]
      next after =>
        simp only [Plan.Preserves, Measured.pure]
        intro a ih sorted
        obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
        change (partition x xs).value.2.Pairwise (· ≤ ·) →
          a.cost + pairs ((partition x xs).value.2.length - 1 -
            (k - (partition x xs).value.1.length - 1)) = pairs (partition x xs).value.2.length at ih
        simp only [partition_sorted _ _ first, List.length_nil, Nat.sub_zero] at ih after
        rw [List.length_cons, pairs_succ, Nat.add_sub_cancel, Nat.add_zero,
          Nat.add_assoc, show xs.length - k = xs.length - 1 - (k - 1) by omega, ih tail]

/-- Selecting the last rank in sorted input spends the full budget,
including when some keys coincide. -/
theorem selectK_increasing (l : List α) (h : l.Pairwise (· ≤ ·)) :
    (selectK l (l.length-1)).cost = pairs l.length := by
  simpa [pairs] using selectK_sorted_cost l h (l.length - 1)

private theorem sorted_rank (l : List α) (h : l.Pairwise (· ≤ ·)) (k : ℕ) (a : α) :
    l[k]? = some a ↔
      (l.filter (· < a)).length ≤ k ∧ k < (l.filter (· ≤ a)).length := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    rcases lt_trichotomy x a with lt | eq | gt
    · cases k <;> simp [lt, lt.le, lt.ne, ih tail]
    · subst x
      have no : l.filter (· < a) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [not_lt.mpr (first y hy)]
      cases k <;> simp [ih tail, no]
    · have no : l.filter (· ≤ a) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [not_le.mpr (gt.trans_le (first y hy))]
      cases k <;> simp [List.filter_cons, ih tail, no, not_le.mpr gt, gt.ne']

/-- The ranks of each key form an interval of length equal to its multiplicity. -/
theorem selectK_rank (l : List α) (k : ℕ) (a : α) :
    (selectK l k).value = some a ↔
      (l.filter (· < a)).length ≤ k ∧ k < (l.filter (· ≤ a)).length := by
  obtain ⟨perm, sorted⟩ := (mergeSort_spec l).2
  rw [(selectK_spec l k).2, sorted_rank _ sorted, (perm.filter (· < a)).length_eq,
    (perm.filter (· ≤ a)).length_eq]

theorem median_spec (l : List α) (h : l ≠ []) :
    ∃ a, (median l).value = some a ∧ (l.filter (· < a)).length ≤ l.length / 2 ∧
      (l.filter (a < ·)).length ≤ l.length / 2 := by
  have len := (mergeSort_spec l).2.1.length_eq
  have pos : 0 < l.length := List.length_pos_iff.mpr h
  have valid : l.length / 2 < (mergeSort l).value.length := by omega
  let a := (mergeSort l).value[l.length / 2]
  have found : (selectK l (l.length / 2)).value = some a := by
    rw [(selectK_spec _ _).2, List.getElem?_eq_getElem valid]
  obtain ⟨lo, hi⟩ := (selectK_rank _ _ _).mp found
  refine ⟨a, found, lo, ?_⟩
  have total : l.length = (l.filter (· ≤ a)).length + (l.filter (a < ·)).length := by
    simpa only [List.countP_eq_length_filter, decide_eq_true_eq, not_le]
      using l.length_eq_countP_add_countP (· ≤ a)
  omega

def extrema : List α → Measured Compare (Option (α × α))
  | [] => .pure none
  | [x] => .pure (some (x,x))
  | x::y::xs =>
    (compareKeys x y).bind fun (a,b) =>
      (extrema xs).bind fun p =>
       match p with
       | none => .pure (some (a,b))
       | some (lo,hi) =>
          (compareKeys a lo).bind fun q =>
            (compareKeys b hi).map fun r => some (q.1,r.2)

def Extremes (l : List α) : Option (α × α) → Prop
 | none => l = []
 | some (a,b) => a ∈ l ∧ b ∈ l ∧ ∀ x ∈ l, a ≤ x ∧ x ≤ b

private theorem compareKeys_eq (x y : α) :
    compareKeys x y = ⟨(min x y, max x y), 1⟩ := by
  by_cases le : x ≤ y
  · simp [compareKeys, Measured.map, le, min_eq_left le, max_eq_right le]
  · simp [compareKeys, Measured.map, le, min_eq_right (le_of_not_ge le),
      max_eq_left (le_of_not_ge le)]

private theorem pair_extremes (x y : α) :
    Extremes [x,y] (some (min x y,max x y)) := by
  rcases le_total x y with h | h
  · simp [Extremes, min_eq_left h, max_eq_right h, h]
  · simp [Extremes, min_eq_right h, max_eq_left h, h]

private theorem append_extremes {l r : List α} {a b c d : α}
    (hl : Extremes l (some (a,b))) (hr : Extremes r (some (c,d))) :
    Extremes (l ++ r) (some (min a c, max b d)) := by
  obtain ⟨al, bl, left⟩ := hl
  obtain ⟨cr, dr, right⟩ := hr
  refine ⟨List.mem_append.mpr ?_, List.mem_append.mpr ?_, ?_⟩
  · rcases le_total a c with h | h
    · exact Or.inl ((min_eq_left h).symm ▸ al)
    · exact Or.inr ((min_eq_right h).symm ▸ cr)
  · rcases le_total b d with h | h
    · exact Or.inr ((max_eq_right h).symm ▸ dr)
    · exact Or.inl ((max_eq_left h).symm ▸ bl)
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ⟨(min_le_left _ _).trans (left _ h).1, (left _ h).2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (right _ h).1, (right _ h).2.trans (le_max_right _ _)⟩

theorem extrema_spec (l : List α) :
    let z := extrema l
    z.cost = (3*(l.length-1))/2 ∧ Extremes l z.value := by
  induction l using extrema.induct with
  | case1 => simp [extrema, Measured.pure, Extremes]
  | case2 x => simp [extrema, Measured.pure, Extremes]
  | case3 x y l ih =>
    obtain ⟨cost, spec⟩ := ih
    cases e : (extrema l).value with
    | none =>
      rw [e] at spec
      change l = [] at spec
      subst l
      simp [extrema, compareKeys_eq, Measured.bind, Measured.pure, pair_extremes]
    | some p =>
      obtain ⟨a,b⟩ := p
      rw [e] at spec
      have pos := List.length_pos_of_mem spec.1
      simp only [extrema, Measured.bind, Measured.map, compareKeys_eq, e, List.length_cons]
      exact ⟨by omega, append_extremes (pair_extremes x y) spec⟩

theorem extrema_select (l : List α) :
    (extrema l).value.map Prod.fst = (selectK l 0).value ∧
    (extrema l).value.map Prod.snd = (selectK l (l.length-1)).value := by
  have h := (extrema_spec l).2
  cases e : (extrema l).value with
  | none =>
    rw [e] at h
    change l = [] at h
    subst l
    simp [(selectK_spec _ _).2, (mergeSort_spec ([] : List α)).2.1.eq_nil]
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [e] at h
    obtain ⟨al, bl, bounds⟩ := h
    constructor
    · symm
      apply (selectK_rank l 0 a).mpr
      have no : l.filter (· < a) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [not_lt.mpr (bounds _ hx).1]
      exact ⟨by simp [no], List.length_filter_pos_iff.mpr ⟨a, al, by simp⟩⟩
    · symm
      apply (selectK_rank l _ b).mpr
      have lt : (l.filter (· < b)).length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨b, bl, by simp⟩
      have le : (l.filter (· ≤ b)).length = l.length :=
        List.length_filter_eq_length_iff.mpr fun x hx => decide_eq_true (bounds _ hx).2
      omega

end AlgorithmAnalysis.Ordering
