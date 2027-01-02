module
public import AlgorithmAnalysis.Sequences.Towers
public import AlgorithmAnalysis.Sequences.Subsequence

/-!
# Comparison bounds at a fixed pile count

Growing the table always pays the cost of the rightmost search path.
Replacement can cost as little as one comparison while the table has one
pile, or as much as a full path once all piles have formed. A decreasing
run placed before or after a plateau realizes these extremes.
-/

@[expose] public section
namespace AlgorithmAnalysis.Towers
open Boundary Subsequence
variable {α : Type} [LinearOrder α]

theorem build_append (xs : List α) (x : α) :
    build (xs ++ [x]) = (build xs).bind (push · (x,xs.length)) := by
  simp [build,List.zipIdx_append,List.foldl_append]

theorem push_cases (a : Table α) (o : Ordered a) (x : Item α) :
    let z := push a x
    (z.value.size = a.size+1 ∧ z.cost = Nat.clog 2 (a.size+1)) ∨
    (z.value.size = a.size ∧ 1 ≤ z.cost ∧ z.cost ≤ Nat.clog 2 (a.size+1)) := by
  obtain ⟨hi,cut⟩ := binary_spec (o.monotone x.1) 0 a.size
  let i := (locate a x.1).value
  have le : i ≤ a.size := by simpa [i,locate] using cut.2.1
  by_cases small : i < a.size
  · right
    refine ⟨?_,?_,hi⟩
    · unfold i at small
      simp only [push,Measured.map,put,write,dite_eq_left small,Array.size_set]
    · simp only [push,Measured.map,locate,← binaryTree_run]
      cases e : a.size with
      | zero => omega
      | succ n =>
        rw [binaryTree]
        simp [Tree.run,Measured.bind]
  · have eq : (binary (taller a x.1) 0 a.size).value = a.size :=
      show i = a.size by omega
    left
    have cost := right_cost (taller a x.1) 0 a.size (by
      intro j low hj
      exact cut.2.2.1 j low (by omega))
    refine ⟨?_,cost⟩
    simp only [push,Measured.map,put,write,locate,eq,lt_self_iff_false,↓reduceDIte,Array.size_push]

theorem build_fixed (xs : List α) :
    let z := build xs
    let k := z.value.size
    k ≤ xs.length ∧ bound k + (xs.length-k) ≤ z.cost ∧
      z.cost ≤ bound k + (xs.length-k) * Nat.clog 2 (k+1) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨len,lower,upper⟩ := ih
    have step := push_cases _ (build_spec xs).1.order (x,xs.length)
    simp only [build_append,Measured.bind,List.length_append,List.length_singleton]
    rcases step with ⟨grow,cost⟩|⟨same,low,high⟩
    · rw [grow,cost,bound,Nat.add_sub_add_right]
      have mono := Nat.clog_mono_right 2
        (show (build xs).value.size+1 ≤ (build xs).value.size+1+1 by omega)
      have := Nat.mul_le_mul_left (xs.length-(build xs).value.size) mono
      omega
    · rw [same,show xs.length+1-(build xs).value.size =
        xs.length-(build xs).value.size+1 by omega,Nat.succ_mul]
      omega

theorem solve_fixed (xs : List α) :
    let z := solve xs
    let k := z.value.1.length
    bound k + (xs.length-k) ≤ z.cost ∧
      z.cost ≤ bound k + (xs.length-k) * Nat.clog 2 (k+1) := by
  simpa [solve,Measured.map,columns] using (build_fixed xs).2

def tops (xs : List α) : List α :=
  (build xs).value.toList.map fun p => p.top.1

theorem tops_length (xs : List α) : (tops xs).length = (build xs).value.size := by
  simp [tops]

private theorem taller_at {xs : List α} {i : ℕ} {y : α} (e : (tops xs)[i]? = some y)
    (x : α) : taller (build xs).value x i = decide (x < y) := by
  rw [tops,List.getElem?_map,Array.getElem?_toList] at e
  obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [taller,h]

theorem final_path (xs left : List α) (x : α) (low : ∀ p ∈ left, p ≤ x)
    (shape : tops xs = left ∨ ∃ y, tops xs = left ++ [y] ∧ x < y) :
    tops (xs ++ [x]) = left ++ [x] ∧
    (build (xs ++ [x])).cost = (build xs).cost + Nat.clog 2 ((tops xs).length+1) := by
  let a := (build xs).value
  have len : left.length ≤ a.size ∧ a.size ≤ left.length+1 := by
    unfold a
    rw [← tops_length]
    rcases shape with h | ⟨y,h,_⟩ <;> simp [h]
  have miss (j : ℕ) (lt : j < left.length) : taller a x j = false := by
    have e : (tops xs)[j]? = some left[j] := by
      rcases shape with h | ⟨y,h,_⟩
      · rw [h,List.getElem?_eq_getElem lt]
      · rw [h,List.getElem?_append_left lt,List.getElem?_eq_getElem lt]
    exact (taller_at e _).trans (decide_eq_false (low _ (List.getElem_mem lt)).not_gt)
  have stop (lt : left.length < 0+a.size) : taller a x left.length = true := by
    rcases shape with h | ⟨y,h,gt⟩
    · have e : a.size = left.length := (tops_length xs).symm.trans (congrArg List.length h)
      omega
    · have e : (tops xs)[left.length]? = some y := by simp [h]
      exact (taller_at e _).trans (decide_eq_true gt)
  have cut := (binary_spec ((build_spec xs).1.order.monotone x) 0 a.size).2
  have atEnd : (locate a x).value = left.length := cut.unique
    ⟨Nat.zero_le _,by omega,fun j _ h => miss j h,stop⟩
  have cost : (locate a x).cost = Nat.clog 2 (a.size+1) :=
    right_cost _ _ _ (fun j _ h => miss j (by omega))
  constructor
  · change (build (xs ++ [x])).value.toList.map _ = _
    rw [build_append]
    change (put a (x,xs.length) (locate a x).value).toList.map _ = _
    rw [atEnd,put,write]
    split
    next inBounds =>
      rw [Array.toList_set,List.map_set]
      change (tops xs).set left.length x = _
      rcases shape with h|⟨y,h,_⟩
      · have sz : a.size = left.length := (tops_length xs).symm.trans (congrArg List.length h)
        omega
      · rw [h,List.set_eq_take_cons_drop _ (by simp),List.take_left,
          List.drop_of_length_le (by simp)]
    next out =>
      rw [Array.toList_push,List.map_append]
      change tops xs ++ [x] = _
      rcases shape with h|⟨y,h,_⟩
      · rw [h]
      · have sz : a.size = (left ++ [y]).length :=
          (tops_length xs).symm.trans (congrArg List.length h)
        simp only [List.length_append,List.length_singleton] at sz
        omega
  · rw [build_append,tops_length]
    exact congrArg ((build xs).cost + ·) cost


def descent (x : ℕ) : ℕ → List ℕ
  | 0 => [x]
  | m+1 => descent (x+1) m ++ [x]

theorem descent_length (x m : ℕ) : (descent x m).length = m+1 := by
  induction m generalizing x <;> simp_all [descent]

theorem extend_plateau (xs : List ℕ) {k : ℕ} (shape : tops xs = List.replicate k 0)
    (d : ℕ) (base : (build xs).cost = bound k + d) (m : ℕ) :
    let ys := xs ++ List.replicate m 0
    tops ys = List.replicate (k+m) 0 ∧ (build ys).cost = bound (k+m) + d := by
  induction m with
  | zero => simpa using And.intro shape base
  | succ m ih =>
    obtain ⟨row,bill⟩ := ih
    obtain ⟨new,cost⟩ := final_path _ _ 0 (by
      intro p hp
      rw [(List.mem_replicate.mp hp).2]) (.inl row)
    rw [row,List.length_replicate,bill] at cost
    simp only [List.replicate_succ' (n := m),← List.append_assoc,Nat.add_succ]
    rw [new,List.replicate_succ' (n := k+m),cost,bound]
    exact ⟨rfl,by omega⟩

theorem descent_last (k m x : ℕ) :
    let xs := List.replicate k 0 ++ descent x m
    tops xs = List.replicate k 0 ++ [x] ∧
    (build xs).cost = bound (k+1) + m * Nat.clog 2 (k+2) := by
  induction m generalizing x with
  | zero =>
    have z := extend_plateau [] (k := 0) rfl 0 rfl k
    simp only [List.nil_append,Nat.zero_add,Nat.add_zero] at z
    obtain ⟨new,cost⟩ := final_path _ _ x (by
      intro p hp
      rw [(List.mem_replicate.mp hp).2]
      exact Nat.zero_le _) (.inl z.1)
    rw [z.1,List.length_replicate,z.2] at cost
    simpa only [descent,bound,Nat.zero_mul,Nat.add_zero] using And.intro new cost
  | succ m ih =>
    obtain ⟨row,bill⟩ := ih (x+1)
    obtain ⟨new,cost⟩ := final_path _ _ x (by
      intro p hp
      rw [(List.mem_replicate.mp hp).2]
      exact Nat.zero_le _) (.inr ⟨x+1,row,Nat.lt_succ_self _⟩)
    rw [bill,row,List.length_append,List.length_replicate,List.length_singleton] at cost
    rw [show k+1+1 = k+2 by omega] at cost
    simp only [descent,← List.append_assoc,Nat.succ_mul]
    rw [new,cost]
    exact ⟨rfl,by omega⟩

theorem solve_upper_sharp (k m : ℕ) :
    let xs := List.replicate k 0 ++ descent 0 m
    xs.length = k+1+m ∧ (solve xs).value.1.length = k+1 ∧
      (solve xs).cost = bound (k+1) + m * Nat.clog 2 (k+2) := by
  obtain ⟨shape,bill⟩ := descent_last k m 0
  refine ⟨by simp [descent_length]; omega,?_,bill⟩
  have e := congrArg List.length shape
  simpa [solve,columns,Measured.map,tops] using e

theorem solve_lower_sharp (k m : ℕ) :
    let xs := descent 0 m ++ List.replicate k 0
    xs.length = k+1+m ∧ (solve xs).value.1.length = k+1 ∧
      (solve xs).cost = bound (k+1) + m := by
  obtain ⟨shape,bill⟩ := descent_last 0 m 0
  have paid : (build (descent 0 m)).cost = bound 1 + m := by
    simpa [show Nat.clog 2 2 = 1 by decide] using bill
  obtain ⟨row,cost⟩ := extend_plateau (descent 0 m) (k := 1) shape m paid k
  rw [Nat.add_comm 1] at row cost
  refine ⟨by simp [descent_length]; omega,?_,cost⟩
  have e := congrArg List.length row
  simpa [solve,columns,Measured.map,tops] using e

end AlgorithmAnalysis.Towers
