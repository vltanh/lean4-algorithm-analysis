module
public import AlgorithmAnalysis.Core.Cost
public import AlgorithmAnalysis.DataStructures.HeapBounds
public import Mathlib.Order.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Binary min-heaps in arrays

Children of position `i` have positions `2*i+1` and `2*i+2`. A repair
moves the smaller child up until the displaced key can stop. Its charge
counts exchanges. Each nonempty extraction pays for a root-to-end swap,
including the singleton case, and the subsequent repair.
-/

@[expose] public section
namespace AlgorithmAnalysis.BinaryHeap
open Measured HeapPaths Finset

inductive Exchange where | swap
def Child (i j : ℕ) := j = 2*i+1 ∨ j = 2*i+2

theorem Child.lt {i j : ℕ} (h : Child i j) : i < j := by unfold Child at h; omega

variable {α : Type} [Inhabited α] [LinearOrder α]
def key (a : Array α) (i : ℕ) := a[i]?.getD default

/-- Heap order on edges whose parent has index at least `i`. -/
def From (a : Array α) (i : ℕ) : Prop :=
  ∀ p j, i ≤ p → Child p j → j < a.size → key a p ≤ key a j

def Valid (a : Array α) := From a 0

def smaller (a : Array α) (i : ℕ) : ℕ :=
  if 2*i+2 < a.size ∧ key a (2*i+2) < key a (2*i+1) then 2*i+2 else 2*i+1

variable {a : Array α} {i j : ℕ}

theorem smaller_child (a : Array α) (i : ℕ) : Child i (smaller a i) := by
  unfold Child smaller
  split <;> simp

theorem smaller_le (c : Child i j) (h : j < a.size) :
    smaller a i < a.size ∧ key a (smaller a i) ≤ key a j := by
  unfold smaller
  split
  next hr =>
    refine ⟨hr.1,?_⟩
    rcases c with rfl | rfl
    · exact hr.2.le
    · exact le_rfl
  next hr =>
    rcases c with rfl | rfl
    · exact ⟨h,le_rfl⟩
    · exact ⟨by omega,le_of_not_gt (fun lt => hr ⟨h,lt⟩)⟩

def swap (a : Array α) (i j : ℕ) := a.swapIfInBounds i j

omit [LinearOrder α] [Inhabited α] in
@[simp] theorem swap_size (a : Array α) (i j : ℕ) : (swap a i j).size = a.size := by simp [swap]

omit [LinearOrder α] [Inhabited α] in
theorem swap_perm (hi : i < a.size) (hj : j < a.size) : (swap a i j).Perm a := by
  simpa [swap, Array.swapIfInBounds, hi, hj] using Array.swap_perm hi hj

omit [LinearOrder α] in
theorem swap_key (hi : i < a.size) (hj : j < a.size) (k : ℕ) :
    key (swap a i j) k = if j = k then key a i else if i = k then key a j else key a k := by
  simp only [swap, Array.swapIfInBounds, dite_eq_left hi, dite_eq_left hj, key, Array.getElem?_swap]
  split_ifs <;> simp [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj]

def sift (a : Array α) (i : ℕ) : Measured Exchange (Array α) :=
  let j := smaller a i
  if j < a.size ∧ key a j < key a i then
    (pay Exchange 1).bind fun _ => sift (swap a i j) j
  else Measured.pure a
termination_by a.size - i
decreasing_by
  have := (smaller_child a i).lt
  rw [swap_size]
  omega

structure Repair (a : Array α) (i : ℕ) (b : Array α) : Prop where
  perm : b.Perm a
  heap : From b i
  fixed : ∀ k < i, key b k = key a k
  raised : ∀ k, i < k → k < a.size → key a k ≤ key b k
  lower : ∀ x, x ≤ key a i → (∀ k, Child i k → k < a.size → x ≤ key a k) → x ≤ key b i

private theorem stop (h : From a (i+1))
    (last : ¬ (smaller a i < a.size ∧ key a (smaller a i) < key a i)) :
    Repair a i a := by
  refine ⟨.refl _,?_,fun _ _ => rfl,fun _ _ _ => le_rfl,fun _ h _ => h⟩
  intro p j ge c bound
  by_cases same : i = p
  · subst p
    obtain ⟨hj,le⟩ := smaller_le c bound
    exact (le_of_not_gt (fun lt => last ⟨hj,lt⟩)).trans le
  exact h p j (by omega) c bound

private theorem descend (h : From a (i+1)) (c : Child i j) (hj : j < a.size) :
    From (swap a i j) (j+1) := by
  have ij := c.lt
  have hi : i < a.size := by omega
  intro p k ge child bound
  rw [swap_size] at bound
  have := child.lt
  rw [swap_key hi hj, swap_key hi hj]
  split_ifs <;> first | omega | exact h p k (by omega) child bound

/-- The new child root is bounded below by its previous key. This keeps
edges intact even at parents that do not lie on the descent path. -/
private theorem liftRepair {b : Array α} (h : From a (i+1)) (c : Child i j)
    (hj : j < a.size) (less : key a j < key a i)
    (low : ∀ k, Child i k → k < a.size → key a j ≤ key a k)
    (ih : Repair (swap a i j) j b) : Repair a i b := by
  have ij := c.lt
  have hi : i < a.size := by omega
  have perm := ih.perm.trans (swap_perm hi hj)
  have top : key b i = key a j := by
    rw [ih.fixed i ij, swap_key hi hj, ite_eq_right (by omega), ite_eq_left rfl]
  have fixed (k : ℕ) (hk : k < j) (ne : i ≠ k) : key b k = key a k := by
    rw [ih.fixed k hk, swap_key hi hj, ite_eq_right (by omega), ite_eq_right ne]
  have raised (k : ℕ) (g : i < k) (hk : k < a.size) : key a k ≤ key b k := by
    rcases lt_trichotomy k j with lt | rfl | gt
    · exact (fixed k lt (by omega)).ge
    · apply ih.lower
      · rw [swap_key hi hj, ite_eq_left rfl]
        exact less.le
      · intro d edge bd
        have := edge.lt
        rw [swap_size] at bd
        rw [swap_key hi hj, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact h _ _ ij edge bd
    · have after := ih.raised k gt (by simpa using hk)
      rwa [swap_key hi hj, ite_eq_right (by omega), ite_eq_right (by omega)] at after
  refine ⟨perm,?_,fun k hk => fixed _ (by omega) (by omega),raised,?_⟩
  · intro p k ge edge hk
    by_cases after : j ≤ p
    · exact ih.heap _ _ after edge hk
    rw [perm.size_eq] at hk
    have := edge.lt
    apply le_trans _ (raised k (by omega) hk)
    by_cases atRoot : i = p
    · subst p
      rw [top]
      exact low _ edge hk
    · rw [fixed p (by omega) atRoot]
      exact h _ _ (by omega) edge hk
  · intro x _ floor
    rw [top]
    exact floor j c hj

theorem sift_spec (a : Array α) (i : ℕ) (h : From a (i+1)) (hi : i < a.size) :
    Repair a i (sift a i).value ∧ Down a.size (i+1) (sift a i).cost := by
  rw [sift]
  dsimp only
  split
  next go =>
    have c := smaller_child a i
    obtain ⟨ok,path⟩ := sift_spec (swap a i (smaller a i)) (smaller a i)
      (descend h c go.1) (by simpa using go.1)
    rw [swap_size] at path
    refine ⟨liftRepair h c go.1 go.2 (fun _ edge bound => (smaller_le edge bound).2) ok, ?_⟩
    simp only [Measured.bind, pay]
    rw [Nat.add_comm 1 _]
    exact Down.next (i := i+1) (j := smaller a i + 1) (by unfold Child at c; omega) path
  next no => exact ⟨stop h no,.stop hi⟩
termination_by a.size - i
decreasing_by
  have := (smaller_child a i).lt
  rw [swap_size]
  omega

/-- Process the suffix of parents in descending order. -/
def buildFrom (a : Array α) (i : ℕ) : ℕ → Measured Exchange (Array α)
  | 0 => Measured.pure a
  | k+1 => (buildFrom a (i+1) k).bind fun b => sift b i

def build (a : Array α) := buildFrom a 0 a.size

theorem buildFrom_spec (a : Array α) (i k : ℕ) (len : i+k = a.size) :
    let z := buildFrom a i k
    z.value.Perm a ∧ From z.value i ∧
      ∃ d : ℕ → ℕ, z.cost = ∑ j ∈ range k, d j ∧
        ∀ j < k, Down a.size (i+j+1) (d j) := by
  induction k generalizing i with
  | zero =>
    refine ⟨.refl _,?_,fun _ => 0, by simp [buildFrom, Measured.pure], by simp⟩
    intro p j ge c h
    change j < a.size at h
    have := c.lt
    omega
  | succ k ih =>
    obtain ⟨perm,heap,d,cost,valid⟩ := ih (i+1) (by omega)
    let b := (buildFrom a (i+1) k).value
    obtain ⟨fixed,path⟩ := sift_spec b i heap (by rw [show b.size = a.size from perm.size_eq]; omega)
    rw [show b.size = a.size from perm.size_eq] at path
    let f : ℕ → ℕ := fun j => if j = 0 then (sift b i).cost else d (j-1)
    refine ⟨fixed.perm.trans perm,fixed.heap,f,?_,?_⟩
    · simp only [buildFrom, Measured.bind, cost, sum_range_succ', f, b]
      simp
    · rintro (_ | j) hj
      · exact path
      · rw [show i+(j+1)+1 = i+1+j+1 by omega]
        exact valid j (by omega)

theorem build_spec (a : Array α) :
    let z := build a
    z.value.Perm a ∧ Valid z.value ∧ z.cost ≤ a.size - RankCarry.pop a.size := by
  obtain ⟨perm,heap,d,b,path⟩ := buildFrom_spec a 0 a.size (by omega)
  exact ⟨perm, heap, b.le.trans (floyd _ d (by simpa using path))⟩

theorem root_min (ok : Valid a) (i : ℕ) (hi : i < a.size) : key a 0 ≤ key a i := by
  by_cases e : i = 0
  · subst i
    exact le_rfl
  · let p := (i-1)/2
    have c : Child p i := by unfold Child p; omega
    exact (root_min ok p (by have := c.lt; omega)).trans (ok p i (Nat.zero_le _) c hi)
termination_by i
decreasing_by exact c.lt

theorem smallest (ok : Valid a) : ∀ x ∈ a.toList, key a 0 ≤ x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [Array.getElem_toList]
  have h : i < a.size := by simpa using hi
  simpa [key, Array.getElem?_eq_getElem h] using root_min ok i h

def shrink (a : Array α) := (swap a 0 (a.size-1)).pop

omit [Inhabited α] [LinearOrder α] in
@[simp] theorem shrink_size (a : Array α) : (shrink a).size = a.size - 1 := by
  simp [shrink]

omit [LinearOrder α] in
theorem shrink_perm (ha : 0 < a.size) : (key a 0 :: (shrink a).toList).Perm a.toList := by
  let b := swap a 0 (a.size-1)
  have perm : b.Perm a := swap_perm ha (by omega)
  have nonempty : b.toList ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [Array.length_toList, perm.size_eq, List.length_nil] at this
    omega
  have eq : b.toList.getLast nonempty = key a 0 := by
    have size : b.size = a.size := perm.size_eq
    have h : b.size - 1 < b.size := by omega
    have e : key b (b.size - 1) = key a 0 := by
      rw [size]
      exact (swap_key ha (show a.size-1 < a.size by omega) _).trans (ite_eq_left rfl)
    rw [Array.getLast_toList, Array.back_eq_getElem]
    simpa [key, Array.getElem?_eq_getElem h] using e
  change (key a 0 :: b.pop.toList).Perm _
  rw [Array.toList_pop, ← eq]
  apply List.Perm.trans _ perm.toList
  have join := List.dropLast_append_getLast nonempty
  exact List.perm_append_comm.trans (List.Perm.of_eq join)

theorem shrink_ready (ok : Valid a) (ha : 0 < a.size) : From (shrink a) 1 := by
  have same (j : ℕ) (pos : 0 < j) (bound : j < (shrink a).size) :
      key (shrink a) j = key a j := by
    rw [shrink_size] at bound
    have b : a.size - 1 < a.size := by omega
    have e : key (shrink a) j = key (swap a 0 (a.size-1)) j := by
      simp only [key, shrink, Array.getElem?_pop, swap_size, ite_eq_left bound]
    rw [e, swap_key ha b, ite_eq_right (by omega), ite_eq_right (by omega)]
  intro p j hp c hj
  have := c.lt
  rw [same p hp (by omega), same j (by omega) hj]
  rw [shrink_size] at hj
  exact ok p j (Nat.zero_le _) c (by omega)

theorem sift_root (h : From a 1) :
    Repair a 0 (sift a 0).value ∧ (sift a 0).cost ≤ Nat.log 2 a.size := by
  by_cases ha : 0 < a.size
  · obtain ⟨r,p⟩ := sift_spec a 0 h ha
    exact ⟨r,Nat.le_log_of_pow_le (by decide) (by simpa using depth p)⟩
  · have no : ¬(smaller a 0 < a.size ∧ key a (smaller a 0) < key a 0) := by omega
    rw [sift]
    simp only [ite_eq_right no, Measured.pure]
    exact ⟨stop h no, Nat.zero_le _⟩

def extract (a : Array α) : Measured Exchange (Option α × Array α) :=
  if a.size = 0 then Measured.pure (none, a) else
    (pay Exchange 1).bind fun _ => (sift (shrink a) 0).map (some (key a 0), ·)

@[simp] theorem extract_empty :
    extract (#[] : Array α) = Measured.pure (none, #[]) := by simp [extract]

theorem extract_spec (ok : Valid a) (ha : 0 < a.size) :
    let z := extract a
    z.value.1 = some (key a 0) ∧ Valid z.value.2 ∧
    (key a 0 :: z.value.2.toList).Perm a.toList ∧
    (∀ x ∈ a.toList, key a 0 ≤ x) ∧ z.cost ≤ 1 + Nat.log 2 (a.size - 1) := by
  obtain ⟨r,c⟩ := sift_root (shrink_ready ok ha)
  simp only [extract, ite_eq_right (show a.size ≠ 0 by omega), Measured.bind, pay, Measured.map]
  rw [shrink_size] at c
  exact ⟨trivial,r.heap,(r.perm.toList.cons _).trans (shrink_perm ha),smallest ok,
    Nat.add_le_add_left c _⟩

/-- Before an upward repair, only the edge entering `i` can be out of order. -/
structure Rising (a : Array α) (i : ℕ) : Prop where
  inside : i < a.size
  ordered : ∀ p j, Child p j → j < a.size → j ≠ i → key a p ≤ key a j
  bridge : ∀ p j, Child p i → Child i j → j < a.size → key a p ≤ key a j

private theorem riseStep {p : ℕ} (h : Rising a i) (edge : Child p i) (lt : key a i < key a p) :
    Rising (swap a p i) p := by
  have hp := edge.lt
  have hi := h.inside
  have b : p < a.size := by omega
  refine ⟨by simp; omega,?_,?_⟩
  · intro q j c hj ne
    have qj := c.lt
    rw [swap_size] at hj
    rw [swap_key b hi, swap_key b hi]
    by_cases e : j = i
    · subst j
      have : q = p := by unfold Child at edge c; omega
      subst q
      simp [show i ≠ p by omega, lt.le]
    · rw [ite_eq_right (Ne.symm e), ite_eq_right (Ne.symm ne)]
      split
      next eq =>
        subst q
        exact h.bridge _ _ edge c hj
      split
      next eq =>
        subst q
        exact lt.le.trans (h.ordered _ _ c hj e)
      exact h.ordered _ _ c hj e
  · intro q j c d hj
    have qp := c.lt
    have pj := d.lt
    have up := h.ordered _ _ c b (by omega)
    rw [swap_size] at hj
    rw [swap_key b hi, ite_eq_right (by omega), ite_eq_right (by omega), swap_key b hi]
    split
    · exact up
    next ne =>
      rw [ite_eq_right (by omega)]
      exact up.trans (h.ordered _ _ d hj (Ne.symm ne))

def rise (a : Array α) (i : ℕ) : Measured Exchange (Array α) :=
  let p := (i-1)/2
  if i = 0 ∨ key a p ≤ key a i then Measured.pure a
  else (pay Exchange 1).bind fun _ => rise (swap a p i) p
termination_by i
decreasing_by omega

theorem rise_spec {a : Array α} {i : ℕ} (h : Rising a i) :
    (rise a i).value.Perm a ∧ Valid (rise a i).value ∧ (rise a i).cost ≤ Nat.log 2 (i+1) := by
  rw [rise]
  dsimp only
  split
  next stop =>
    refine ⟨.refl _,?_,Nat.zero_le _⟩
    intro p j _ c hj
    by_cases e : j = i
    · subst j
      have eq : p = (i-1)/2 ∧ 0 < i := by unfold Child at c; omega
      rw [eq.1]
      exact stop.resolve_left (by omega)
    exact h.ordered _ _ c hj e
  next go =>
    have hi := h.inside
    let p := (i-1)/2
    have c : Child p i := by unfold Child p; omega
    have le : key a i < key a p := lt_of_not_ge (fun bad => go (.inr bad))
    obtain ⟨perm,valid,cost⟩ := rise_spec (riseStep h c le)
    have hp : p < a.size := by unfold p; omega
    refine ⟨perm.trans (swap_perm hp hi),valid,?_⟩
    simp only [Measured.bind, pay]
    rw [Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ i+1 by omega),
      show (i+1)/2 = p+1 by unfold p; omega, Nat.add_comm 1]
    exact Nat.add_le_add_right cost 1
termination_by i
decreasing_by omega

def insert (a : Array α) (x : α) := rise (a.push x) a.size

theorem insert_spec (ok : Valid a) (x : α) :
    let z := insert a x
    z.value.toList.Perm (a.toList ++ [x]) ∧ Valid z.value ∧ z.cost ≤ Nat.log 2 (a.size+1) := by
  have h : Rising (a.push x) a.size := by
    refine ⟨by simp,?_,?_⟩
    · intro p j c hj ne
      have := c.lt
      rw [Array.size_push] at hj
      have same (k : ℕ) (hk : k < a.size) : key (a.push x) k = key a k := by
        simp only [key, Array.getElem?_push, ite_eq_right (show k ≠ a.size by omega)]
      rw [same _ (by omega), same _ (by omega)]
      exact ok p j (Nat.zero_le _) c (by omega)
    · intro p j _ d hj
      have := d.lt
      rw [Array.size_push] at hj
      omega
  obtain ⟨perm,valid,cost⟩ := rise_spec h
  exact ⟨by simpa [insert] using perm.toList,valid,cost⟩

end AlgorithmAnalysis.BinaryHeap
