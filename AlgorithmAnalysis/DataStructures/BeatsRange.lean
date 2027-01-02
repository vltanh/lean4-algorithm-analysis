module
public import AlgorithmAnalysis.DataStructures.BeatsTree

/-!
# Range caps and queries

A full interval descends only if the cap reaches the second largest key.
The return value includes the sum on the interval before the update.
-/

@[expose] public section
namespace AlgorithmAnalysis.Beats

variable {h : ℕ} {t : Tree} {xs : List ℕ}

def run (c : ℕ) : ℕ → Tree → ℕ → ℕ → Measured Event (Tree × ℕ)
  | 0,t,i,j =>
    .pure (if i = 0 ∧ 0 < j then (limit c t, (info t).total) else (t,0))
  | h+1,t,i,j =>
    if j ≤ i ∨ 2^(h+1) ≤ i then .pure (t,0)
    else if i = 0 ∧ 2^(h+1) ≤ j ∧ (info t).next ≤ c then
      .pure (limit c t, (info t).total)
    else
      let p := push t
      (run c h p.1 i j).bind fun a =>
      (run c h p.2 (i-2^h) (j-2^h)).bind fun b =>
      Measured.tick Event (join a.1 b.1, a.2 + b.2)

def edit (c : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _,_,[] => []
  | i,j,x::xs =>
    (if i = 0 ∧ 0 < j then min c x else x) :: edit c (i-1) (j-1) xs

theorem edit_length (c i j : ℕ) (xs : List ℕ) :
    (edit c i j xs).length = xs.length := by
  induction xs generalizing i j <;> simp_all [edit]

theorem edit_append (c i j : ℕ) (a b : List ℕ) :
    edit c i j (a ++ b) = edit c i j a ++ edit c (i-a.length) (j-a.length) b := by
  induction a generalizing i j with
  | nil => simp [edit]
  | cons x a ih =>
    simp only [List.cons_append, edit, ih, List.length_cons, Nat.sub_sub]
    rw [Nat.add_comm 1]

theorem edit_empty (c : ℕ) {i j : ℕ} (e : j ≤ i ∨ xs.length ≤ i) :
    edit c i j xs = xs := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at e
    rw [edit, ite_eq_right (by omega), ih (by omega)]

theorem edit_full (c : ℕ) {j : ℕ} (e : xs.length ≤ j) :
    edit c 0 j xs = clip c xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at e
    rw [edit, ite_eq_left (by omega), Nat.zero_sub, ih (by omega)]
    rfl

private theorem split_list (xs ys : List ℕ) (i j : ℕ) :
    ((xs ++ ys).take j).drop i =
      (xs.take j).drop i ++ (ys.take (j-xs.length)).drop (i-xs.length) := by
  rw [List.take_append, List.drop_append]
  by_cases h : xs.length ≤ j
  · rw [show (xs.take j).length = xs.length by rw [List.length_take]; omega]
  · rw [show j - xs.length = 0 by omega]
    simp

theorem Valid.correct (v : Valid h t xs) (c i j : ℕ) :
    Valid h (run c h t i j).value.1 (edit c i j xs) ∧
    (run c h t i j).value.2 = ((xs.take j).drop i).sum := by
  induction h generalizing t xs i j with
  | zero =>
    cases v
    cases i <;> cases j <;> simp [run, edit, Measured.pure, info, single] <;> exact .leaf
  | succ h ih =>
    have len := v.length
    rw [run]
    split
    next e =>
      rw [edit_empty c (by omega), List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      exact ⟨v,rfl⟩
    split
    next e =>
      rw [e.1, edit_full c (by omega), List.take_of_length_le (by omega), List.drop_zero]
      exact ⟨v.limit e.2.2,v.summary.sum⟩
    obtain ⟨a,b,vl,vr,rfl⟩ := v.push
    obtain ⟨al,sl⟩ := ih vl i j
    obtain ⟨ar,sr⟩ := ih vr (i-2^h) (j-2^h)
    simp only [Measured.bind, Measured.tick, edit_append, split_list, vl.length,
      List.sum_append, sl, sr]
    exact ⟨al.join ar,trivial⟩

/-- The number of internal dyadic intervals cut by the request. -/
def boundary : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | h+1,i,j =>
    if j ≤ i ∨ 2^(h+1) ≤ i then 0
    else if i = 0 ∧ 2^(h+1) ≤ j then 0
    else boundary h i j + (boundary h (i-2^h) (j-2^h) + 1)

theorem boundary_eq (h i j : ℕ) (u : SegmentTree.Tree ℕ) (ok : SegmentTree.Valid h u) :
    boundary h i j = (SegmentTree.query h u i j).cost := by
  induction h generalizing i j u with
  | zero => rfl
  | succ h ih =>
    cases u with
    | leaf => cases ok
    | branch l _ r =>
      rcases ok with ⟨vl,vr,_⟩
      rw [boundary, SegmentTree.query]
      split
      · rfl
      split
      · rfl
      simp only [Measured.bind, ih i j _ vl, ih _ _ _ vr]

theorem boundary_worst (h : ℕ) :
    (∀ i j, boundary h i j ≤ 2*h-1) ∧
    ∃ i j, i ≤ j ∧ j ≤ 2^h ∧ boundary h i j = 2*h-1 := by
  have v := (SegmentTree.build_spec (fun _ => 1) h 0).1
  simpa only [← boundary_eq h _ _ _ v] using SegmentTree.query_worst _ _ v

theorem Valid.read_cost (v : Valid h t xs) (i j : ℕ) {c : ℕ} (le : (info t).peak ≤ c) :
    (run c h t i j).cost = boundary h i j := by
  induction h generalizing t xs i j with
  | zero => rfl
  | succ h ih =>
    have fit := v.summary.le.trans le
    rw [run, boundary]
    split
    · rfl
    simp only [fit, and_true]
    split
    · rfl
    obtain ⟨a,b,vl,vr,rfl⟩ := v.push
    have cl := (v.summary.bound _ (List.mem_append.mpr (.inl vl.summary.mem))).trans le
    have cr := (v.summary.bound _ (List.mem_append.mpr (.inr vr.summary.mem))).trans le
    simp only [Measured.bind, Measured.tick, ih vl _ _ cl, ih vr _ _ cr]

def rangeSum (h : ℕ) (t : Tree) (i j : ℕ) : Measured Event ℕ :=
  (run (info t).peak h t i j).map Prod.snd

theorem Valid.rangeSum_spec (v : Valid h t xs) (i j : ℕ) :
    (rangeSum h t i j).Ensures (2*h-1) (· = ((xs.take j).drop i).sum) :=
  ⟨(v.read_cost i j le_rfl).trans_le ((boundary_worst h).1 i j), (v.correct _ i j).2⟩

theorem Valid.rangeSum_sharp (v : Valid h t xs) :
    ∃ i j, i ≤ j ∧ j ≤ 2^h ∧ (rangeSum h t i j).cost = 2*h-1 := by
  obtain ⟨i,j,le,b,eq⟩ := (boundary_worst h).2
  exact ⟨i,j,le,b,(v.read_cost i j le_rfl).trans eq⟩

end AlgorithmAnalysis.Beats
