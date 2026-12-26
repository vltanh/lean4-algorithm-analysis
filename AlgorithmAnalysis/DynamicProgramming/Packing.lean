module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.List.Basic

/-!
# Knapsack and partition by capacity

Each row stores a feasible subsequence together with its profit at
every capacity. Both options read the row for the remaining items,
so a zero-weight item is available only once per occurrence. The event
counter charges the fill of each cell in a nonempty suffix row.
-/

@[expose] public section
namespace AlgorithmAnalysis.Packing
variable {α : Type}

structure Pick (α : Type) where
  gain : ℕ
  items : List α

inductive Cell | fill

def total (f : α → ℕ) (xs : List α) := (xs.map f).sum

def Best (weight profit : α → ℕ) (xs : List α) (c : ℕ) (p : Pick α) :=
  p.items.Sublist xs ∧ total weight p.items ≤ c ∧ total profit p.items = p.gain ∧
  ∀ ys : List α, ys.Sublist xs → total weight ys ≤ c → total profit ys ≤ p.gain

def choose (weight profit : α → ℕ) (x : α) {c : ℕ} (prev : Fin (c + 1) → Pick α)
    (j : Fin (c + 1)) : Pick α :=
  let skip := prev j
  if weight x ≤ j.val then
    let tail := prev ⟨j.val - weight x, by omega⟩
    if skip.gain < profit x + tail.gain then ⟨profit x + tail.gain, x :: tail.items⟩ else skip
  else skip

def table (weight profit : α → ℕ) (c : ℕ) : List α → Measured Cell (Fin (c + 1) → Pick α)
  | [] => .pure (fun _ => ⟨0, []⟩)
  | x :: xs => (table weight profit c xs).bind fun prev =>
      Measured.tabulate fun j => ⟨choose weight profit x prev j, 1⟩

def pack (weight profit : α → ℕ) (c : ℕ) (xs : List α) :=
  (table weight profit c xs).map fun row => row (Fin.last c)

def subsetSum (c : ℕ) (xs : List ℕ) :=
  (pack id id c xs).map fun p => if p.gain = c then some p.items else none

def partition (xs : List ℕ) :=
  if xs.sum % 2 = 0 then subsetSum (xs.sum / 2) xs else .pure none

variable {w p : α → ℕ} {x : α} {xs ys : List α} {c : ℕ} {z s t : Pick α}

@[simp] theorem total_cons (f : α → ℕ) (x : α) (xs : List α) :
    total f (x :: xs) = f x + total f xs := by
  simp [total]

@[simp] theorem total_id (xs : List ℕ) : total id xs = xs.sum := by
  simp [total]

theorem total_perm (f : α → ℕ) (h : xs.Perm ys) : total f xs = total f ys :=
  (h.map f).sum_eq

/-- Every feasible sublist either skips the head or takes it and uses
only the residual capacity on the tail. -/
theorem Best.upper (skip : Best w p xs c s) (take : Best w p xs (c - w x) t)
    {gain : ℕ} (left : s.gain ≤ gain) (right : w x ≤ c → p x + t.gain ≤ gain)
    (ys : List α) (sub : ys.Sublist (x :: xs)) (cap : total w ys ≤ c) :
    total p ys ≤ gain := by
  rcases List.sublist_cons_iff.mp sub with h | ⟨r, rfl, h⟩
  · exact (skip.2.2.2 _ h cap).trans left
  rw [total_cons] at cap ⊢
  have le := take.2.2.2 _ h (by omega)
  exact (Nat.add_le_add_left le _).trans (right (by omega))

theorem choose_spec (x : α) (prev : Fin (c + 1) → Pick α)
    (ok : ∀ j, Best w p xs j.val (prev j)) (j : Fin (c + 1)) :
    Best w p (x :: xs) j.val (choose w p x prev j) := by
  let k : Fin (c + 1) := ⟨j.val - w x, by omega⟩
  have skip := ok j
  have take : Best w p xs (j.val - w x) (prev k) := ok k
  simp only [choose]
  split
  next fits =>
    split
    next better =>
      change (prev j).gain < p x + (prev k).gain at better
      refine ⟨take.1.cons_cons _, ?_, ?_, skip.upper take better.le (fun _ => le_rfl)⟩
      · rw [total_cons]
        change w x + total w (prev k).items ≤ j.val
        have cap := take.2.1
        omega
      rw [total_cons, take.2.2.1]
    next worse =>
      exact ⟨skip.1.cons _, skip.2.1, skip.2.2.1,
        skip.upper take le_rfl (fun _ => le_of_not_gt worse)⟩
  next large =>
    exact ⟨skip.1.cons _, skip.2.1, skip.2.2.1,
      skip.upper take le_rfl (fun h => (large h).elim)⟩

theorem table_spec (w p : α → ℕ) (c : ℕ) (xs : List α) :
    let z := table w p c xs
    z.cost = xs.length * (c + 1) ∧ ∀ j, Best w p xs j.val (z.value j) := by
  induction xs with
  | nil => simp [table, Measured.pure, Best, total]
  | cons x xs ih =>
    obtain ⟨cost, ok⟩ := ih
    simp only [table, Measured.bind, cost, Measured.tabulate_value, Measured.tabulate_cost]
    exact ⟨by simp [Nat.succ_mul], choose_spec x _ ok⟩

theorem pack_spec (w p : α → ℕ) (c : ℕ) (xs : List α) :
    let z := pack w p c xs
    z.cost = xs.length * (c + 1) ∧ Best w p xs c z.value := by
  obtain ⟨cost, ok⟩ := table_spec w p c xs
  exact ⟨cost, ok (Fin.last c)⟩

/-- A competitor may be in any order, provided the available
multiplicity of each item is respected. -/
theorem Best.bound (h : Best w p xs c z) (sub : ys.Subperm xs) (cap : total w ys ≤ c) :
    total p ys ≤ z.gain := by
  obtain ⟨r, perm, mem⟩ := sub
  rw [← total_perm p perm]
  exact h.2.2.2 r mem ((total_perm w perm).trans_le cap)

theorem Best.mono {d : ℕ} (h : Best w p xs c s) (k : Best w p ys d t)
    (sub : xs.Subperm ys) (cap : c ≤ d) : s.gain ≤ t.gain := by
  rw [← h.2.2.1]
  exact k.bound (h.1.subperm.trans sub) (h.2.1.trans cap)

theorem pack_mono (w p : α → ℕ) {d : ℕ} (sub : xs.Subperm ys) (cap : c ≤ d) :
    (pack w p c xs).value.gain ≤ (pack w p d ys).value.gain :=
  (pack_spec w p c xs).2.mono (pack_spec w p d ys).2 sub cap

/-- Reordering may change the witness returned on a tie. The optimum
profit and the number of filled cells are invariant. -/
theorem pack_perm (w p : α → ℕ) (c : ℕ) (perm : xs.Perm ys) :
    (pack w p c xs).value.gain = (pack w p c ys).value.gain ∧
    (pack w p c xs).cost = (pack w p c ys).cost := by
  refine ⟨le_antisymm (pack_mono w p perm.subperm le_rfl)
    (pack_mono w p perm.symm.subperm le_rfl), ?_⟩
  rw [(pack_spec w p c xs).1, (pack_spec w p c ys).1, perm.length_eq]

theorem subsetSum_spec (c : ℕ) (xs : List ℕ) :
    let z := subsetSum c xs
    z.cost = xs.length * (c + 1) ∧
      (∀ ys, z.value = some ys → ys.Sublist xs ∧ ys.sum = c) ∧
      (z.value = none ↔ ¬∃ ys, List.Sublist ys xs ∧ ys.sum = c) := by
  obtain ⟨cost, sub, cap, eq, bound⟩ := pack_spec id id c xs
  simp only [total_id] at cap eq bound
  have hit : (pack id id c xs).value.gain = c ↔ ∃ ys, List.Sublist ys xs ∧ ys.sum = c := by
    constructor
    · exact fun h => ⟨_, sub, eq.trans h⟩
    rintro ⟨ys, mem, sum⟩
    exact le_antisymm (eq.symm.trans_le cap) (sum.symm.trans_le (bound _ mem sum.le))
  simp only [subsetSum, Measured.map, cost, ← hit]
  split
  next h => simp [h, sub, eq]
  next h => simp [h]

theorem half_complement {xs ys : List ℕ} (even : xs.sum % 2 = 0)
    (sub : ys.Sublist xs) (half : ys.sum = xs.sum / 2) :
    ∃ zs, (ys ++ zs).Perm xs ∧ ys.sum = zs.sum := by
  obtain ⟨zs, perm⟩ := sub.exists_perm_append
  refine ⟨zs, perm.symm, ?_⟩
  have sum := perm.sum_eq
  rw [List.sum_append] at sum
  omega

theorem split_iff (xs : List ℕ) :
    (∃ ys zs : List ℕ, (ys ++ zs).Perm xs ∧ ys.sum = zs.sum) ↔
    xs.sum % 2 = 0 ∧ ∃ ys, List.Sublist ys xs ∧ ys.sum = xs.sum / 2 := by
  constructor
  · rintro ⟨ys, zs, perm, eq⟩
    obtain ⟨r, order, sub⟩ := List.exists_perm_sublist (List.sublist_append_left ys zs) perm
    have sum := perm.sum_eq
    rw [List.sum_append] at sum
    exact ⟨by omega, r, sub, order.sum_eq.trans (by omega)⟩
  rintro ⟨even, ys, sub, half⟩
  exact ⟨ys, half_complement even sub half⟩

theorem partition_cost (xs : List ℕ) :
    (partition xs).cost = if xs.sum % 2 = 0 then xs.length * (xs.sum / 2 + 1) else 0 := by
  unfold partition
  split
  · exact (subsetSum_spec _ _).1
  rfl

theorem partition_spec (xs : List ℕ) :
    (partition xs).Ensures (xs.length * (xs.sum / 2 + 1)) (fun result =>
      (∀ ys, result = some ys → ∃ zs, (ys ++ zs).Perm xs ∧ ys.sum = zs.sum) ∧
      (result = none ↔ ¬∃ ys zs : List ℕ, (ys ++ zs).Perm xs ∧ ys.sum = zs.sum)) := by
  refine ⟨by rw [partition_cost]; split <;> simp, ?_⟩
  rw [split_iff]
  unfold partition
  split
  next even =>
    obtain ⟨_, sound, complete⟩ := subsetSum_spec (xs.sum / 2) xs
    refine ⟨?_, by simpa only [even, true_and] using complete⟩
    intro ys eq
    obtain ⟨sub, half⟩ := sound _ eq
    exact half_complement even sub half
  next odd => simp [Measured.pure, odd]

section Balance

@[simp] theorem total_append (f : α → ℕ) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  simp [total, List.sum_append]

/-- The lighter side of every division fits in half the total load. -/
theorem Best.lighter (h : Best w w xs (total w xs / 2) z) (a b : List α)
    (perm : (a ++ b).Perm xs) : min (total w a) (total w b) ≤ total w z.items := by
  rw [h.2.2.1]
  have sum := total_perm w perm
  rw [total_append] at sum
  rcases le_total (total w a) (total w b) with le | le
  · rw [min_eq_left le]
    exact h.bound ((List.sublist_append_left a b).subperm.trans perm.subperm) (by omega)
  rw [min_eq_right le]
  exact h.bound ((List.sublist_append_right a b).subperm.trans perm.subperm) (by omega)

variable [DecidableEq α]

theorem complement_perm (sub : ys.Sublist xs) : (ys ++ xs.diff ys).Perm xs := by
  obtain ⟨zs, perm⟩ := sub.exists_perm_append
  have cancel : (ys ++ zs).diff ys = zs := by
    clear perm sub
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.cons_append, List.diff_cons, List.erase_cons_head]
      exact ih
  have rest := perm.diff (List.Perm.refl ys)
  rw [cancel] at rest
  exact (rest.append_left ys).trans perm.symm

/-- Schedule jobs of duration w on two identical processors. The first
list maximizes load subject to half the total. The second list contains
the remaining jobs. Computing the complement does not fill table cells. -/
def balance (w : α → ℕ) (xs : List α) :=
  (pack w w (total w xs / 2) xs).map fun r => (r.items, xs.diff r.items)

/-- The returned division minimizes both makespan and load difference.
The comparison includes all assignments and job orders. -/
theorem balance_spec (w : α → ℕ) (xs : List α) :
    let z := balance w xs
    let a := z.value.1
    let b := z.value.2
    z.cost = xs.length * (total w xs / 2 + 1) ∧ a.Sublist xs ∧ b.Sublist xs ∧
    (a ++ b).Perm xs ∧ total w a ≤ total w b ∧
    ∀ r s, (r ++ s).Perm xs →
      total w b ≤ max (total w r) (total w s) ∧
      total w b - total w a ≤ max (total w r) (total w s) - min (total w r) (total w s) := by
  let a := (pack w w (total w xs / 2) xs).value.items
  let b := xs.diff a
  obtain ⟨cost, best⟩ := pack_spec w w (total w xs / 2) xs
  have perm : (a ++ b).Perm xs := complement_perm best.1
  have sum := total_perm w perm
  rw [total_append] at sum
  have cap : total w a ≤ total w xs / 2 := best.2.1
  have light : total w a ≤ total w b := by omega
  refine ⟨cost, best.1, List.diff_sublist _ _, perm, light, ?_⟩
  intro r s other
  have smaller : min (total w r) (total w s) ≤ total w a := best.lighter r s other
  have fixed := total_perm w other
  rw [total_append] at fixed
  change total w b ≤ _ ∧ total w b - total w a ≤ _
  omega

theorem partition_iff_balance (xs : List ℕ) :
    (partition xs).value.isSome = true ↔
      (balance id xs).value.1.sum = (balance id xs).value.2.sum := by
  obtain ⟨_, _, _, perm, light, optimal⟩ := balance_spec id xs
  simp only [total_id] at light optimal
  constructor
  · intro success
    obtain ⟨ys, eq⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨zs, both, same⟩ := (partition_spec xs).2.1 ys eq
    have le := (optimal ys zs both).1
    have sums := perm.sum_eq.trans both.sum_eq.symm
    rw [List.sum_append, List.sum_append] at sums
    omega
  intro eq
  apply Option.isSome_iff_ne_none.mpr
  exact fun h => (partition_spec xs).2.2.mp h ⟨_, _, perm, eq⟩

end Balance
end AlgorithmAnalysis.Packing
