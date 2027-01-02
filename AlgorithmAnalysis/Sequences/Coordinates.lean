module
public import AlgorithmAnalysis.Sequences.Frequency

/-! Dense coordinate compression using comparison sorting, one adjacent
scan and one lower-bound query per input occurrence. -/
@[expose] public section
namespace AlgorithmAnalysis.Coordinates
open Measured AlgorithmAnalysis.Ordering Frequency
variable {α : Type} [LinearOrder α]

def runs : List α → Measured Compare (List α)
  | [] => .pure []
  | [x] => .pure [x]
  | x::y::l =>
    (runs (y::l)).bind fun t => tick Compare (if x < y then x::t else t)

theorem runs_spec (xs : List α) (h : xs.Pairwise (· ≤ ·)) :
    let z := runs xs
    z.value.Pairwise (· < ·) ∧ (∀ a, a ∈ z.value ↔ a ∈ xs) ∧
      z.value.length ≤ xs.length ∧ z.cost = xs.length-1 := by
  match xs with
  | [] => simp [runs,Measured.pure]
  | [x] => simp [runs,Measured.pure]
  | x::y::xs =>
    obtain ⟨fst,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨strict,mem,len,c⟩ := runs_spec (y::xs) tail
    simp only [runs,Measured.bind,tick,c]
    split
    next lt =>
      refine ⟨List.pairwise_cons.mpr ⟨?_,strict⟩,by simp [mem],by simpa using len,by simp⟩
      intro a ha
      have hx := (mem a).mp ha
      rcases List.mem_cons.mp hx with rfl|inlist
      · exact lt
      · exact lt.trans_le ((List.pairwise_cons.mp tail).1 a inlist)
    next ge =>
      have xy := le_antisymm (fst y List.mem_cons_self) (le_of_not_gt ge)
      subst x
      exact ⟨strict,by simp [mem],by simp at len ⊢; omega,by simp⟩
termination_by xs.length

def dictionary (xs : List α) := (mergeSort xs).bind runs

structure Index (xs ys : List α) : Prop where
  order : ys.Pairwise (· < ·)
  owns : ∀ x, x ∈ ys ↔ x ∈ xs
  size : ys.length ≤ xs.length

theorem dictionary_spec (xs : List α) :
    Index xs (dictionary xs).value ∧
    (dictionary xs).cost ≤ sortBudget xs.length + (xs.length-1) := by
  have ⟨perm,sorted⟩ := (mergeSort_spec xs).2
  obtain ⟨s,m,l,c⟩ := runs_spec _ sorted
  rw [perm.length_eq] at l c
  exact ⟨⟨s,fun x => (m x).trans perm.mem_iff,l⟩,by
    simp only [dictionary,Measured.bind,c,sortBudget]
    have := mergeSort_comparisons xs
    omega⟩

def rank (ys : List α) (x : α) := (Boundary.lower (vector ys) x).reprice Compare 1

theorem lookup {xs ys : List α} (ok : Index xs ys) (i : Fin ys.length) :
    (rank ys (ys.get i)).value = i.val := by
  have mono := vector_mono (ok.order.imp (fun h => le_of_lt h))
  obtain ⟨le,cut⟩ := (Boundary.lower_spec (vector ys) mono (ys.get i)).2
  let r := (Boundary.lower (vector ys) (ys.get i)).value
  change r = i.val
  have same : ∀ j, (vector ys).get j = ys.get j := by
    intro j
    change (vector ys)[j.val] = _
    simp [vector]
  have hi : ¬i.val < r := fun h => lt_irrefl _ (by simpa only [same] using (cut i).mp h)
  by_contra! h
  have ri : r < i.val := by omega
  have strict := List.pairwise_iff_getElem.mp ok.order r i.val (ri.trans i.isLt) i.isLt ri
  have bad : r < r := (cut ⟨r,ri.trans i.isLt⟩).mpr (by rw [same]; exact strict)
  omega

theorem order_iff {xs ys : List α} (ok : Index xs ys) {x y : α}
    (a : x ∈ xs) (b : y ∈ xs) :
    (rank ys x).value < (rank ys y).value ↔ x < y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((ok.owns x).mpr a)
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((ok.owns y).mpr b)
  rw [lookup ok,lookup ok]
  have strict : StrictMono ys.get := by
    intro u v h
    exact List.pairwise_iff_getElem.mp ok.order u v u.isLt v.isLt h
  exact strict.lt_iff_lt.symm

def compress (xs : List α) : Measured Compare (List α × List ℕ) :=
  (dictionary xs).bind fun ys => (batch (rank ys) xs).map (ys,·)

theorem compress_spec (xs : List α) :
    let z := compress xs
    let d := z.value.1.length
    Index xs z.value.1 ∧ z.value.2 = xs.map (fun x => (rank z.value.1 x).value) ∧
    z.cost ≤ sortBudget xs.length + (xs.length-1) + xs.length * Nat.clog 2 (d+1) := by
  obtain ⟨ok,c⟩ := dictionary_spec xs
  let ys := (dictionary xs).value
  have mono := vector_mono (ok.order.imp (fun h => le_of_lt h))
  have one : ∀ x, (rank ys x).Ensures (Nat.clog 2 (ys.length+1))
      (fun b => b = (rank ys x).value) := by
    intro x
    exact ⟨by simpa [rank,Measured.reprice,ys] using (Boundary.lower_spec _ mono x).1,rfl⟩
  obtain ⟨cost,val⟩ := batch_uniform _ _ _ one xs
  exact ⟨ok,val,Nat.add_le_add c cost⟩

end AlgorithmAnalysis.Coordinates
