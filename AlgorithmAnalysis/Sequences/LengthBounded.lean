module
public import AlgorithmAnalysis.Sequences.MaxSegment
public import AlgorithmAnalysis.Sequences.Prefixes
public import AlgorithmAnalysis.Sequences.TrailingMin

/-!
# Maximum subarray with a prescribed length range

For an endpoint `lo+i`, the possible starts range from `i-k` to `i`
when the maximum length is `lo+k`. Subtract the least prefix in this
window from the prefix at the endpoint. Emitting minima during the
initial growth accounts for every endpoint without padding the input.
-/

@[expose] public section
namespace AlgorithmAnalysis.LengthBounded
open List Prefixes MonotoneWindow

def interval (xs : List ℤ) (i j : ℕ) := (xs.take j).drop i

theorem infix_iff (xs ys : List ℤ) :
    ys <:+: xs ↔ ∃ i j, i ≤ j ∧ j ≤ xs.length ∧ ys = interval xs i j := by
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨a.length,(a++ys).length,by simp,by simp,?_⟩
    rw [interval,List.take_left,List.drop_left]
  · rintro ⟨i,j,_,_,rfl⟩
    exact (List.drop_suffix i (xs.take j)).isInfix.trans (List.take_prefix j xs).isInfix

theorem interval_sum (xs : List ℤ) {i j : ℕ} (le : i ≤ j) :
    (interval xs i j).sum = (xs.take j).sum - (xs.take i).sum := by
  have eq := (xs.take j).sum_take_add_sum_drop i
  rw [List.take_take,min_eq_left le] at eq
  unfold interval
  omega

theorem prefix_get (s : ℤ) (xs : List ℤ) {i : ℕ} (le : i ≤ xs.length) :
    (starts s xs)[i]? = some (s + (xs.take i).sum) := by
  induction xs generalizing i s with
  | nil =>
    have : i = 0 := by simpa using le
    simp [this,starts]
  | cons x xs ih =>
    cases i with
    | zero => simp [starts]
    | succ i =>
      rw [starts,List.getElem?_cons_succ,ih _ (Nat.le_of_succ_le_succ le),
        List.take_succ_cons,List.sum_cons,Int.add_assoc]

theorem starts_length (s : ℤ) (xs : List ℤ) : (starts s xs).length = xs.length + 1 := by
  induction xs generalizing s <;> simp_all [starts]

theorem window_mem (xs : List ℤ) {i : ℕ} (hi : i ≤ xs.length) (k : ℕ) (z : ℤ) :
    z ∈ ((starts 0 xs).take (i+1)).drop (i-k) ↔
      ∃ j, i-k ≤ j ∧ j ≤ i ∧ (xs.take j).sum = z := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨r,m⟩
    rw [List.getElem?_drop,List.getElem?_take] at m
    split at m
    next lt =>
      rw [prefix_get _ _ (by omega),Int.zero_add,Option.some.injEq] at m
      exact ⟨i-k+r,by omega,by omega,m⟩
    · cases m
  · rintro ⟨j,left,right,rfl⟩
    refine ⟨j-(i-k),?_⟩
    rw [List.getElem?_drop,Nat.add_sub_of_le left,List.getElem?_take,
      ite_eq_left (by omega),prefix_get _ _ (right.trans hi),Int.zero_add]

def scores (lo k : ℕ) (xs : List ℤ) : Joint Event (List ℤ) :=
  let p := starts 0 xs
  (TrailingMin.minima k (p.take (p.length-lo))).map fun ms =>
    List.zipWith (fun m y => y - m.getD 0) ms (p.drop lo)

theorem scores_length (lo k : ℕ) (xs : List ℤ) :
    (scores lo k xs).value.length = xs.length+1-lo := by
  simp only [scores,Joint.map,List.length_zipWith,(TrailingMin.minima_spec _ _).1,
    List.length_take,List.length_drop,starts_length,min_eq_left (Nat.sub_le _ _),min_self]

structure EndBest (lo k : ℕ) (xs : List ℤ) (i : ℕ) (v : ℤ) : Prop where
  attained : ∃ j, i-k ≤ j ∧ j ≤ i ∧ (interval xs j (lo+i)).sum = v
  bound : ∀ j, i-k ≤ j → j ≤ i → (interval xs j (lo+i)).sum ≤ v

theorem scores_get (lo k : ℕ) (xs : List ℤ) {i : ℕ} (hi : lo+i ≤ xs.length) :
    ∃ v, (scores lo k xs).value[i]? = some v ∧ EndBest lo k xs i v := by
  let p := starts 0 xs
  have len : p.length = xs.length+1 := starts_length _ _
  have b : i < (p.take (p.length-lo)).length := by rw [List.length_take]; omega
  have low := (TrailingMin.minima_spec k (p.take (p.length-lo))).2.1 i b
  rw [List.take_take,min_eq_left (by omega)] at low
  let window := (p.take (i+1)).drop (i-k)
  have mem : (xs.take i).sum ∈ window :=
    (window_mem _ (by omega) _ _).mpr ⟨i,Nat.sub_le _ _,le_rfl,rfl⟩
  obtain ⟨m,e⟩ : ∃ m, window.min? = some m := by
    cases e : window.min? with
    | none => rw [List.min?_eq_none_iff.mp e] at mem; cases mem
    | some m => exact ⟨m,rfl⟩
  obtain ⟨occ,least⟩ := List.min?_eq_some_iff.mp e
  have wh : i ≤ xs.length := by omega
  refine ⟨(xs.take (lo+i)).sum - m,?_,?_,?_⟩
  · change _ = some window.min? at low
    rw [e] at low
    unfold p at low
    simp only [scores,Joint.map,List.getElem?_zipWith,low,List.getElem?_drop,prefix_get _ _ hi,
      Int.zero_add,Option.getD_some]
  · obtain ⟨j,a,c,d⟩ := (window_mem xs wh _ _).mp occ
    exact ⟨j,a,c,by rw [interval_sum _ (by omega),d]⟩
  · intro j left right
    have sm := least _ ((window_mem xs wh k _).mpr ⟨j,left,right,rfl⟩)
    rw [interval_sum _ (by omega)]
    omega


def Allowed (lo hi : ℕ) (xs ys : List ℤ) :=
  ys <:+: xs ∧ lo ≤ ys.length ∧ ys.length ≤ hi

theorem scores_best (lo k : ℕ) (xs : List ℤ) {v : ℤ}
    (win : (scores lo k xs).value.max? = some v) :
    MaxSegment.Optimum (Allowed lo (lo+k) xs) v := by
  obtain ⟨mem,top⟩ := List.max?_eq_some_iff.mp win
  constructor
  · obtain ⟨i,m⟩ := List.mem_iff_getElem?.mp mem
    have b : i < (scores lo k xs).value.length := (List.getElem?_eq_some_iff.mp m).choose
    rw [scores_length] at b
    obtain ⟨w,e,ok⟩ := scores_get lo k xs (i := i) (by omega)
    rw [m,Option.some.injEq] at e
    obtain ⟨j,left,right,sum⟩ := ok.attained
    refine ⟨interval xs j (lo+i),⟨(infix_iff _ _).mpr ⟨j,lo+i,by omega,by omega,rfl⟩,?_⟩,
      sum.trans e.symm⟩
    rw [interval,List.length_drop,List.length_take]
    omega
  · rintro ys ⟨sub,left,right⟩
    obtain ⟨j,r,jr,b,rfl⟩ := (infix_iff xs ys).mp sub
    have len : (interval xs j r).length = r-j := by
      rw [interval,List.length_drop,List.length_take,min_eq_left b]
    rw [len] at left right
    obtain ⟨w,e,ok⟩ := scores_get lo k xs (i := r-lo) (by omega)
    have best := ok.bound j (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at best
    exact best.trans (top w (List.mem_iff_getElem?.mpr ⟨_,e⟩))

def maximum : List ℤ → Measured MaxSegment.Comparison (Option ℤ)
  | [] => .pure none
  | x::xs => (maximum xs).bind fun m =>
    match m with
    | none => .pure (some x)
    | some y => Measured.tick MaxSegment.Comparison (some (max x y))

theorem maximum_spec (xs : List ℤ) :
    (maximum xs).value = xs.max? ∧ (maximum xs).cost = xs.length-1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [maximum,Measured.bind,ih.1,ih.2,List.length_cons,List.max?_cons]
    cases e : xs.max? with
    | none => rw [List.max?_eq_none_iff.mp e]; exact ⟨rfl,rfl⟩
    | some y =>
      have nonempty : xs ≠ [] := fun h => by rw [h,List.max?_nil] at e; cases e
      have : 0 < xs.length := List.length_pos_of_ne_nil nonempty
      exact ⟨rfl,by simp only [Measured.tick]; omega⟩

def solve (lo hi : ℕ) (xs : List ℤ) : Joint Event (Option ℤ) :=
  if hi < lo then .pure none
  else (scores lo (hi-lo) xs).bind fun ys => Joint.atEvent .test (maximum ys)

theorem solve_value (lo hi : ℕ) (xs : List ℤ) :
    (solve lo hi xs).value = if hi < lo then none else (scores lo (hi-lo) xs).value.max? := by
  rw [solve]
  split
  · rfl
  · exact (maximum_spec _).1

theorem none_iff (lo hi : ℕ) (xs : List ℤ) :
    (solve lo hi xs).value = none ↔ hi < lo ∨ xs.length < lo := by
  rw [solve_value]
  split
  · simp_all
  · rw [List.max?_eq_none_iff,← List.length_eq_zero_iff,scores_length]
    omega

theorem solve_spec (lo hi : ℕ) (xs : List ℤ) :
    match (solve lo hi xs).value with
    | none => ∀ ys, ¬Allowed lo hi xs ys
    | some v => MaxSegment.Optimum (Allowed lo hi xs) v := by
  cases eq : (solve lo hi xs).value with
  | none =>
    have h := (none_iff _ _ _).mp eq
    rintro ys ⟨sub,left,right⟩
    have := sub.length_le
    omega
  | some v =>
    rw [solve_value] at eq
    split at eq
    · cases eq
    next h =>
      have b := scores_best _ _ _ eq
      rwa [Nat.add_sub_of_le (by omega)] at b

theorem solve_cost (lo hi : ℕ) (xs : List ℤ) (le : lo ≤ hi) :
    let m := xs.length+1-lo
    let k := hi-lo
    let z := solve lo hi xs
    z.cost .test = (minima (k+1) ((starts 0 xs).take m)).cost .test + (m-1) ∧
    z.cost .test ≤ limit (k+1) m + (m-1) ∧ z.cost .copy ≤ m-k := by
  let p := starts 0 xs
  let m := xs.length+1-lo
  have len : (p.take m).length = m := by
    rw [List.length_take,starts_length,min_eq_left (Nat.sub_le _ _)]
  obtain ⟨_,_,tests,copies⟩ := TrailingMin.minima_spec (hi-lo) (p.take m)
  rw [len] at tests copies
  have charge := (maximum_spec (scores lo (hi-lo) xs).value).2
  rw [scores_length] at charge
  simp only [solve,ite_eq_right (Nat.not_lt_of_ge le),Joint.bind,Joint.atEvent,Pi.add_apply,
    Pi.single_apply,charge,reduceCtorEq,↓reduceIte,Nat.add_zero]
  simp only [scores,Joint.map,starts_length]
  refine ⟨?_,Nat.add_le_add_right tests _,copies⟩
  rw [TrailingMin.minima,TrailingMin.run_cost]
  rfl


def differences (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | x::xs => (x-s)::differences x xs

theorem differences_length (s : ℤ) (xs : List ℤ) :
    (differences s xs).length = xs.length := by
  induction xs generalizing s <;> simp_all [differences]

theorem realize (s : ℤ) (xs ys : List ℤ) :
    (starts s (differences s xs ++ ys)).take (xs.length+1) = s::xs := by
  induction xs generalizing s with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    rw [differences,List.cons_append,starts,show s+(x-s)=x by omega,List.length_cons,
      List.take_succ_cons,ih]

private theorem hard (k n : ℕ) :
    ∃ xs : List ℤ, xs.length = n ∧
      (minima (k+1) (0::xs)).cost .test = limit (k+1) (n+1) := by
  cases k with
  | zero =>
    refine ⟨List.replicate n 0,List.length_replicate,?_⟩
    rw [minima,MonotoneWindow.singleton]
    rfl
  | succ k =>
    refine ⟨pattern 0 1 (k+1) 0 n,pattern_length _ _ _ _ _,?_⟩
    let q := Deque.empty.push (0,(0 : ℤ))
    have one : MonotoneWindow.insert (0,(0 : ℤ)) .empty = .pure q := by
      rw [MonotoneWindow.insert]
      rfl
    have h := pattern_cost (by decide : (0:ℤ) < 1) (k+1) n 0 0 k
      (lo := 0) (q := q) (by omega) (by omega) rfl
    rw [minima,run_step,one]
    change 0 + (run 0 1 k q (pattern 0 1 (k+1) 0 n)).cost .test = limit _ _
    simp [limit]
    simp only [Nat.zero_add,offset,ite_true,Nat.add_sub_cancel] at h
    omega

/-- Every prescribed length range admits an input attaining the comparison
bound. The adversarial sequence of prefix sums is realized by differences. -/
theorem solve_sharp (lo hi n : ℕ) (le : lo ≤ hi) :
    let m := n+1-lo
    ∃ xs : List ℤ, xs.length = n ∧
      (solve lo hi xs).cost .test = limit (hi-lo+1) m + (m-1) := by
  by_cases small : n < lo
  · let xs : List ℤ := List.replicate n 0
    have len : xs.length = n := List.length_replicate
    refine ⟨xs,len,?_⟩
    have c := (solve_cost lo hi xs le).2.1
    rw [len,show n+1-lo=0 by omega] at c
    have b : limit (hi-lo+1) 0 = 0 := by simp [limit]
    simp only [b] at c
    rw [show n+1-lo=0 by omega,b]
    exact Nat.eq_zero_of_le_zero c
  · obtain ⟨ps,size,eq⟩ := hard (hi-lo) (n-lo)
    let xs := differences 0 ps ++ List.replicate lo 0
    have len : xs.length = n := by
      unfold xs
      rw [List.length_append,differences_length,size,List.length_replicate]
      omega
    refine ⟨xs,len,?_⟩
    have c := (solve_cost lo hi xs le).1
    have e : n+1-lo = ps.length+1 := by omega
    rw [len,e,realize,eq] at c
    rw [e,size]
    rwa [size] at c

end AlgorithmAnalysis.LengthBounded
