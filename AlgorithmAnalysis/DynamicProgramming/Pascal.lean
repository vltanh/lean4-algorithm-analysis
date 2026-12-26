module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.DynamicProgramming.Grid
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Pascal's recurrence for rows and individual coefficients

An event is one addition of coefficients. The row algorithm retains all
positive columns up to the requested width. For one entry, a rectangle
of dependencies suffices. Both methods treat the boundary as free.
-/

@[expose] public section
namespace AlgorithmAnalysis.Pascal

inductive Addition | add

/-- Column `i` stores the coefficient at `i+1`. Column zero of the
mathematical triangle has the constant value one. -/
def advance {w : ℕ} (_ : ℕ) (prev : Fin w → ℕ) (i : Fin w) : Measured Addition ℕ :=
  let left := if h : i.val = 0 then 1 else prev ⟨i.val-1, by omega⟩
  Measured.tick Addition (left + prev i)

def row (n w : ℕ) := Measured.layers (fun _ : Fin w => 0) advance n

theorem advance_spec {w n : ℕ} (prev : Fin w → ℕ)
    (right : ∀ i, prev i = n.choose (i.val+1)) (i : Fin w) :
    (advance n prev i).cost = 1 ∧
    (advance n prev i).value = (n+1).choose (i.val+1) := by
  refine ⟨rfl, ?_⟩
  simp only [advance, Measured.tick_value, right, Nat.choose_succ_succ']
  split
  · next h => simp [h]
  · next h => rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]

theorem row_spec (n w : ℕ) :
    (row n w).cost = n * w ∧ ∀ i, (row n w).value i = n.choose (i.val+1) := by
  simpa only [row,Nat.mul_one] using
    Measured.layers_uniform (fun _ : Fin w => 0) advance
      (fun j i x => x = j.choose (i.val+1)) 1
      (fun i => (Nat.choose_eq_zero_of_lt (by omega : 0 < i.val+1)).symm)
      (fun _ prev ok => advance_spec prev ok) n

def last (n : ℕ) : ℕ → Measured Addition ℕ
  | 0 => pure 1
  | w+1 => (fun r => r (Fin.last w)) <$> row n (w+1)

theorem last_spec (n w : ℕ) :
    (last n w).cost = n*w ∧ (last n w).value = n.choose w := by
  cases w with
  | zero => simp [last]
  | succ w =>
    simp only [last,Measured.fmap_cost,Measured.fmap_value]
    exact ⟨(row_spec _ _).1,(row_spec _ _).2 _⟩

/-- Use symmetry to limit the width of a prefix of Pascal's triangle. -/
def byRows (n k : ℕ) : Measured Addition ℕ :=
  if k ≤ n then last n (min k (n-k)) else pure 0

theorem byRows_spec (n k : ℕ) :
    (byRows n k).cost = n * min k (n-k) ∧ (byRows n k).value = n.choose k := by
  unfold byRows
  split
  · next h =>
    refine ⟨(last_spec _ _).1, (last_spec _ _).2.trans ?_⟩
    rcases le_total k (n-k) with hk | hk
    · rw [min_eq_left hk]
    · rw [min_eq_right hk,Nat.choose_symm h]
  · next h =>
    simp [Nat.sub_eq_zero_of_le (by omega : n ≤ k),Nat.choose_eq_zero_of_lt (by omega : n < k)]

/-- A path to a corner ends in a step from either adjacent side. -/
def rule : Grid.Rule Unit Unit ℕ :=
  ⟨fun _ => 1, fun _ => 1, fun _ _ below right _ => below + right⟩

theorem grid_spec (xs ys : List Unit) :
    (Grid.solve rule xs ys).cost = xs.length * ys.length ∧
      (Grid.solve rule xs ys).value = (xs.length + ys.length).choose xs.length := by
  apply Grid.solve_spec rule (fun a b x => x = (a.length + b.length).choose a.length)
  · intro ys
    simp [rule]
  · intro a as
    simp [rule]
  · intro a as b bs x y z hx hy _
    simp only [rule,hx,hy,List.length_cons,Nat.add_succ,Nat.succ_add,Nat.choose_succ_succ]

/-- Only the rectangle with side lengths `k` and `n-k` is needed. -/
def single (n k : ℕ) : Measured Addition ℕ :=
  if k ≤ n then
    (Grid.solve rule (List.replicate k ()) (List.replicate (n-k) ())).reprice Addition 1
  else pure 0

theorem single_spec (n k : ℕ) :
    (single n k).cost = k * (n-k) ∧ (single n k).value = n.choose k := by
  unfold single
  split
  · next h =>
    simpa [Measured.reprice, Nat.add_sub_of_le h] using
      grid_spec (List.replicate k ()) (List.replicate (n-k) ())
  · next h =>
    simp [Nat.sub_eq_zero_of_le (by omega : n ≤ k),Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem savings (n k : ℕ) :
    (byRows n k).value = (single n k).value ∧
      (byRows n k).cost = (single n k).cost + (min k (n-k)) ^ 2 := by
  rw [(byRows_spec _ _).2,(single_spec _ _).2,(byRows_spec _ _).1,(single_spec _ _).1]
  refine ⟨rfl,?_⟩
  by_cases h : k ≤ n
  · have eq := Nat.add_sub_of_le h
    rcases le_total k (n-k) with hk | hk
    · rw [min_eq_left hk,pow_two,Nat.mul_comm n,← Nat.mul_add,Nat.add_comm (n-k),eq]
    · rw [min_eq_right hk,pow_two,← Nat.add_mul,eq]
  · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ k)]

end AlgorithmAnalysis.Pascal
