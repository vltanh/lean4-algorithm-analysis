module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.DynamicProgramming.BlockSums
public import AlgorithmAnalysis.DynamicProgramming.MonotoneRows
import Mathlib.Tactic.Ring

/-!
# Splitting a sequence into blocks of minimum squared sum

For exactly k nonempty blocks on n entries, layer p needs only the
prefix lengths p through p+n-k. These leave enough positions for
the remaining blocks. Subtract p from the row and cut indices to
use a common rectangle in every layer.
-/

@[expose] public section
namespace AlgorithmAnalysis.SquarePartition
open BlockSums MonotoneRows Fenwick

theorem quadrangle {a b c d : ℕ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    (c-a)^2+(d-b)^2 ≤ (c-b)^2+(d-a)^2 := by
  have eq : (c-a)^2+(d-b)^2 + 2*(b-a)*(d-c) = (c-b)^2+(d-a)^2 := by
    rw [show c-a = b-a+(c-b) by omega, show d-b = c-b+(d-c) by omega,
      show d-a = b-a+(c-b)+(d-c) by omega]
    ring
  omega

def candidate (p d : ℕ → ℕ) (k i j : ℕ) := d j+(p (k+1+i)-p (k+j))^2

/-- Any cut beyond the row index loses to the legal cut zero. -/
def matrix (p d : ℕ → ℕ) (k i j : ℕ) :=
  if j ≤ i then candidate p d k i j else candidate p d k i 0+1

variable {p d : ℕ → ℕ} {k i j m n : ℕ} {xs : List ℕ}

theorem legal (p d : ℕ → ℕ) (k m i : ℕ) :
    (best (matrix p d k) m i).1 ≤ i := by
  have h := best_spec (matrix p d k) m i
  have le := h.least 0 le_rfl (Nat.zero_le _)
  rw [h.value] at le
  by_contra fail
  simp [matrix,fail] at le

theorem ordered (hp : Monotone p) (d : ℕ → ℕ) (k n m : ℕ) :
    Ordered (matrix p d k) n m := by
  intro i j ij _
  let a := matrix p d k
  let u := (best a m i).1
  let v := (best a m j).1
  have iu : u ≤ i := legal p d k m i
  by_contra! rev
  change v < u at rev
  have vi : v ≤ i := rev.le.trans iu
  have q := quadrangle (hp (show k+v ≤ k+u by omega))
    (hp (show k+u ≤ k+1+i by omega)) (hp (show k+1+i ≤ k+1+j by omega))
  have left := best_spec a m i
  have right := best_spec a m j
  have early : a i u < a i v := by
    change a i (best a m i).1 < _
    rw [← left.value]
    exact lt_of_not_ge (fun e => (Nat.not_le.mpr rev) (left.first v right.left right.right e))
  have late : a j v ≤ a j u := right.value ▸ right.least u left.left left.right
  simp only [a,matrix,ite_eq_left iu,ite_eq_left vi,ite_eq_left (iu.trans ij),
    ite_eq_left (vi.trans ij),candidate] at early late
  omega

inductive Split : List ℕ → ℕ → ℕ → Prop
  | empty : Split [] 0 0
  | snoc {k r : ℕ} {xs ys : List ℕ} : Split xs k r → ys ≠ [] →
      Split (xs++ys) (k+1) (r+ys.sum^2)

theorem Split.enough {r : ℕ} (h : Split xs k r) : k ≤ xs.length := by
  induction h with
  | empty => exact le_rfl
  | @snoc k r xs ys _ non ih =>
    have b := List.length_pos_of_ne_nil non
    rw [List.length_append]
    omega

theorem split_iff (xs : List ℕ) (k r : ℕ) :
    Split xs k r ↔ ∃ gs : List (List ℕ), gs.flatten = xs ∧ gs.length = k ∧
      (∀ g ∈ gs, g ≠ []) ∧ (gs.map (fun g => g.sum^2)).sum = r := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[],rfl,rfl,by simp,rfl⟩
    | @snoc k r xs ys _ hy ih =>
      obtain ⟨gs,e,l,h,v⟩ := ih
      refine ⟨gs++[ys],by simp [e],by simp [l],?_,by simp [v]⟩
      intro g m
      rcases List.mem_append.mp m with m|m
      · exact h g m
      · exact List.mem_singleton.mp m ▸ hy
  · rintro ⟨gs,rfl,rfl,h,rfl⟩
    induction gs using List.reverseRecOn with
    | nil => exact .empty
    | append_singleton gs g ih =>
      simp only [List.flatten_append,List.flatten_singleton,List.length_append,
        List.length_singleton,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
      exact .snoc (ih (fun y m => h _ (by simp [m]))) (h _ (by simp))

structure Optimum (xs : List ℕ) (k r : ℕ) : Prop where
  witness : Split xs k r
  lower : ∀ v, Split xs k v → r ≤ v

theorem one_block (xs : List ℕ) (h : xs ≠ []) : Optimum xs 1 (xs.sum^2) := by
  constructor
  · simpa using Split.snoc Split.empty h
  · intro v e
    cases e with
    | snoc a _ =>
      cases a
      simp

def Row (xs : List ℕ) (k m : ℕ) (d : ℕ → ℕ) :=
  ∀ i ≤ m, Optimum (xs.take (k+i)) k (d i)

theorem candidate_feasible (prev : Row xs k m d) (room : k+1+i ≤ xs.length)
    (b : i ≤ m) (h : j ≤ i) :
    Split (xs.take (k+1+i)) (k+1) (candidate (prefixes xs) d k i j) := by
  let endp := k+1+i
  let cut := k+j
  let ys := block xs cut endp
  have short : cut < endp := by unfold cut endp; omega
  have pos : 0 < ys.length := by rw [show ys.length = endp-cut from BlockSums.length room]; omega
  have eq := take_block xs short.le
  have val := BlockSums.sum xs short.le
  have ok := Split.snoc (prev j (h.trans b)).witness (List.ne_nil_of_length_pos pos)
  change Split (xs.take cut ++ block xs cut endp) (k+1) _ at ok
  rw [eq] at ok
  unfold candidate
  rw [val]
  exact ok

theorem candidate_lower (prev : Row xs k m d) (room : k+1+i ≤ xs.length)
    (b : i ≤ m) {v : ℕ} (split : Split (xs.take (k+1+i)) (k+1) v) :
    ∃ j ≤ i, candidate (prefixes xs) d k i j ≤ v := by
  generalize e : xs.take (k+1+i) = all at split
  cases split with
  | @snoc _ r us ys left non =>
    have eLen := congrArg List.length e
    rw [List.length_take,min_eq_left room,List.length_append] at eLen
    have le := left.enough
    have pos := List.length_pos_of_ne_nil non
    let j := us.length-k
    have len : k+j = us.length := Nat.add_sub_of_le le
    have ji : j ≤ i := by omega
    have early : xs.take (k+j) = us := by
      have pre := congrArg (List.take (k+j)) e
      rw [List.take_take,min_eq_left (by omega)] at pre
      exact pre.trans (by rw [len,List.take_left])
    have bound := (prev j (ji.trans b)).lower r (by rw [early]; exact left)
    refine ⟨j,ji,?_⟩
    rw [candidate,prefix_eq,prefix_eq,early,e,List.sum_append,Nat.add_sub_cancel_left]
    exact Nat.add_le_add_right bound _

theorem extend (prev : Row xs k m d) (room : k+1+i ≤ xs.length) (b : i ≤ m)
    {z : ℕ × ℕ} (h : First (matrix (prefixes xs) d k i) 0 m z) :
    Optimum (xs.take (k+1+i)) (k+1) z.2 := by
  have zb : z.1 ≤ i := by
    rw [h.unique (best_spec _ _ _)]
    exact legal _ _ _ _ _
  constructor
  · rw [h.value,matrix,ite_eq_left zb]
    exact candidate_feasible prev room b zb
  · intro v split
    obtain ⟨j,le,cost⟩ := candidate_lower prev room b split
    have sm := h.least _ (Nat.zero_le j) (le.trans b)
    rw [matrix,ite_eq_left le] at sm
    exact sm.trans cost

def initial (p : ℕ → ℕ) (m : ℕ) : Measured Probe (ℕ → ℕ) :=
  (Measured.materialize Probe (fun i : Fin (m+1) => (p (1+i.val))^2)).map
    (fun v i => v ⟨min i m,by omega⟩)

def store (row : List (ℕ × ℕ)) : ℕ → ℕ :=
  let a := row.toArray
  fun i => (a[i]?.getD (0,0)).2

def table (p : ℕ → ℕ) (m : ℕ) : ℕ → Measured Probe (ℕ → ℕ)
  | 0 => initial p m
  | u+1 => (table p m u).bind fun d =>
    (MonotoneRows.solve (matrix p d (u+1)) (m+1) m).map store

theorem initial_spec (room : 1+m ≤ xs.length) :
    Row xs 1 m (initial (prefixes xs) m).value ∧
      (initial (prefixes xs) m).cost = m+1 := by
  simp only [initial,Measured.materialize_exact,Measured.map,and_true]
  intro i b
  simp only [cache_at,min_eq_left b,prefix_eq]
  apply one_block
  apply List.ne_nil_of_length_pos
  simp only [List.length_take]
  omega

def budget (m u : ℕ) := (m+1)+u*(m+1+m*bits (m+1))

theorem table_spec (u : ℕ) (room : u+1+m ≤ xs.length) :
    let z := table (prefixes xs) m u
    Row xs (u+1) m z.value ∧ z.cost ≤ budget m u := by
  induction u with
  | zero =>
    obtain ⟨ok,cost⟩ := initial_spec room
    exact ⟨ok,by simpa [table,budget] using cost.le⟩
  | succ u ih =>
    obtain ⟨prev,price⟩ := ih (by omega)
    obtain ⟨_,get,work⟩ := MonotoneRows.solve_spec
      (ordered (prefixes_mono xs) (table (prefixes xs) m u).value (u+1) (m+1) m)
    simp only [table,Measured.bind,Measured.map]
    constructor
    · intro i b
      obtain ⟨v,e,h⟩ := get i (Nat.lt_succ_of_le b)
      dsimp only [store]
      rw [List.getElem?_toArray,e,Option.getD_some]
      exact extend prev (by omega) b h
    · rw [budget,Nat.succ_mul]
      unfold budget at price
      omega

def solve (xs : List ℕ) (k : ℕ) : Measured Probe (Option ℕ) :=
  match k with
  | 0 => .pure (if xs.isEmpty then some 0 else none)
  | u+1 =>
    if k ≤ xs.length then
      let m := xs.length-k
      (table (prefixes xs) m u).map (fun d => some (d m))
    else .pure none

theorem solve_spec (xs : List ℕ) (k : ℕ) :
    let z := solve xs k
    (∀ r, z.value = some r → Optimum xs k r) ∧
    (z.value = none ↔ xs.length < k ∨ k = 0 ∧ xs ≠ []) ∧
    z.cost ≤ budget (xs.length-k) (k-1) := by
  cases k with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨?_,by simp [solve,Measured.pure],Nat.zero_le _⟩
      intro r e
      obtain rfl : 0 = r := Option.some.inj e
      exact ⟨.empty,fun _ _ => Nat.zero_le _⟩
    | cons a xs => simp [solve,Measured.pure]
  | succ u =>
    by_cases fit : u+1 ≤ xs.length
    · let m := xs.length-(u+1)
      have e : u+1+m = xs.length := Nat.add_sub_of_le fit
      obtain ⟨ok,w⟩ := table_spec (xs := xs) u e.le
      have last := ok m le_rfl
      rw [e,List.take_length] at last
      refine ⟨?_,by simp [solve,fit,Measured.map,Nat.not_lt.mpr fit],?_⟩
      · intro r h
        simp only [solve,ite_eq_left fit,Measured.map,Option.some.injEq] at h
        exact h ▸ last
      · simpa [solve,fit,Measured.map,m] using w
    · simp [solve,fit,Measured.pure,Nat.lt_of_not_ge fit]

theorem none_iff (xs : List ℕ) (k : ℕ) :
    (solve xs k).value = none ↔ ¬ ∃ r, Split xs k r := by
  constructor
  · rintro none ⟨r,h⟩
    rcases (solve_spec xs k).2.1.mp none with short|⟨rfl,non⟩
    · exact (Nat.not_le.mpr short) h.enough
    · cases h
      exact non rfl
  · intro no
    cases e : (solve xs k).value with
    | none => rfl
    | some r => exact False.elim (no ⟨r,((solve_spec xs k).1 r e).witness⟩)

end AlgorithmAnalysis.SquarePartition
