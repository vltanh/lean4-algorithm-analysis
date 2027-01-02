module
public import AlgorithmAnalysis.DataStructures.BeatsRange

/-!
# Amortized cost of segment tree beats

Sum the numbers of distinct keys at the internal nodes. Partial coverage
introduces at most one new key. At a fully covered node a recursive call
merges at least two keys, so every split away from the boundary pays for
itself. The accounting uses the represented leaves, independent of when
a pending cap is pushed.
-/

@[expose] public section
namespace AlgorithmAnalysis.Beats

variable {h : ℕ} {t : Tree} {xs : List ℕ}

def potential : ℕ → List ℕ → ℕ
  | 0,_ => 0
  | h+1,xs =>
    xs.toFinset.card + potential h (xs.take (2^h)) + potential h (xs.drop (2^h))

theorem potential_join (a b : List ℕ) (ha : a.length = 2^h) :
    potential (h+1) (a ++ b) = (a ++ b).toFinset.card + potential h a + potential h b := by
  rw [potential, ← ha, List.take_left, List.drop_left]

theorem potential_le (h : ℕ) (xs : List ℕ) : potential h xs ≤ h * xs.length := by
  induction h generalizing xs with
  | zero => simp [potential]
  | succ h ih =>
    have a := ih (xs.take (2^h))
    have b := ih (xs.drop (2^h))
    have eq : h * (xs.take (2^h)).length + h * (xs.drop (2^h)).length = h * xs.length := by
      rw [← Nat.mul_add, ← List.length_append, List.take_append_drop]
    have := List.toFinset_card_le xs
    rw [potential, Nat.succ_mul]
    omega

theorem Valid.potential_ge (v : Valid h t xs) : 2^h-1 ≤ potential h xs := by
  induction h generalizing t xs with
  | zero => simp
  | succ h ih =>
    have pos := Finset.card_pos.mpr ⟨_,List.mem_toFinset.mpr v.summary.mem⟩
    obtain ⟨a,b,vl,vr,rfl⟩ := v.push
    rw [potential_join a b vl.length, Nat.pow_succ]
    have := Nat.two_pow_pos h
    have := ih vl
    have := ih vr
    omega

theorem potential_clip (c h : ℕ) (xs : List ℕ) : potential h (clip c xs) ≤ potential h xs := by
  induction h generalizing xs with
  | zero => exact le_rfl
  | succ h ih =>
    rw [potential, potential, clip, List.toFinset_map, ← List.map_take, ← List.map_drop]
    exact Nat.add_le_add (Nat.add_le_add Finset.card_image_le (ih _)) (ih _)

private theorem mem_edit (c i j y : ℕ) (m : y ∈ edit c i j xs) : y = c ∨ y ∈ xs := by
  induction xs generalizing i j with
  | nil => cases m
  | cons x xs ih =>
    rw [edit, List.mem_cons] at m
    rcases m with rfl | m
    · rw [List.mem_cons]
      split <;> omega
    · rcases ih _ _ m with e | hy
      · exact .inl e
      · exact .inr (.tail _ hy)

theorem edit_card (c i j : ℕ) (xs : List ℕ) :
    (edit c i j xs).toFinset.card ≤ xs.toFinset.card + 1 := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le c xs.toFinset)
  intro y m
  rw [Finset.mem_insert, List.mem_toFinset]
  exact mem_edit _ _ _ _ (List.mem_toFinset.mp m)

theorem boundary_full (h j : ℕ) (full : 2^h ≤ j) : boundary h 0 j = 0 := by
  cases h with
  | zero => rfl
  | succ => rw [boundary]; split <;> simp [full]

theorem Valid.amortized (v : Valid h t xs) (c i j : ℕ) :
    (run c h t i j).cost + potential h (edit c i j xs) ≤
    potential h xs + 2 * boundary h i j := by
  induction h generalizing t xs i j with
  | zero => exact le_rfl
  | succ h ih =>
    have len := v.length
    rw [run, boundary]
    split
    next empty =>
      rw [edit_empty c (by omega)]
      simp [Measured.pure]
    split
    next fast =>
      rw [fast.1, edit_full c (by omega), ite_eq_left ⟨rfl,fast.2.1⟩]
      simpa [Measured.pure] using potential_clip c (h+1) xs
    next slow =>
      have parent :
          (edit c i j xs).toFinset.card + 1 ≤ xs.toFinset.card +
            (if i = 0 ∧ 2^(h+1) ≤ j then 0 else 2) := by
        split
        next e =>
          have drop := v.summary.drop (c := c) (by omega)
          rw [e.1, edit_full c (by omega)]
          omega
        · have := edit_card c i j xs
          omega
      obtain ⟨a,b,vl,vr,rfl⟩ := v.push
      have left := ih vl i j
      have right := ih vr (i-2^h) (j-2^h)
      rw [edit_append, vl.length] at parent ⊢
      rw [potential_join _ _ vl.length, potential_join _ _ ((edit_length _ _ _ a).trans vl.length)]
      simp only [Measured.bind, Measured.tick]
      split
      next full =>
        rw [full.1, boundary_full h j (by rw [Nat.pow_succ] at full; omega)] at left
        rw [full.1, Nat.zero_sub,
          boundary_full h _ (by rw [Nat.pow_succ] at full; omega)] at right
        rw [ite_eq_left full, full.1, Nat.zero_sub] at parent
        rw [full.1, Nat.zero_sub]
        omega
      next part =>
        rw [ite_eq_right part] at parent
        omega

theorem run_bound (c h : ℕ) (t : Tree) (i j : ℕ) :
    (run c h t i j).cost ≤ 2^h-1 := by
  induction h generalizing t i j with
  | zero => exact le_rfl
  | succ h ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    simp only [Measured.bind, Measured.tick, Nat.pow_succ]
    have := ih (push t).1 i j
    have := ih (push t).2 (i-2^h) (j-2^h)
    have := Nat.two_pow_pos h
    omega

private theorem limit_same : limit (info t).peak t = t := by
  cases t <;> simp [limit, info, single, lower]

private theorem duplicate_cost (v : Valid h t xs) (zero : 0 ∈ xs) (one : 1 ∈ xs)
    (j : ℕ) (full : 2^(h+1) ≤ j) :
    (run 0 (h+1) (join t t) 0 j).cost =
    (run 0 h t 0 j).cost + ((run 0 h t 0 (j-2^h)).cost + 1) := by
  have a := v.summary
  have nz := a.second 0 zero (a.bound 1 one)
  have slow : ¬ (0 = 0 ∧ 2^(h+1) ≤ j ∧ (info (join t t)).next ≤ 0) := by
    change ¬ (_ ∧ _ ∧ (combine (info t) (info t)).next ≤ 0)
    simp [combine, equal, nz.ne']
  have e : push (join t t) = (t,t) := by
    simp [push, join, combine, equal, limit_same]
  have := Nat.two_pow_pos (h+1)
  rw [run, ite_eq_right (by omega), ite_eq_right slow]
  simp only [Measured.bind, Measured.tick, e, Nat.zero_sub]

/-- Repeating a pair of unequal leaves forces every internal node to split. -/
theorem run_sharp (h : ℕ) :
    ∃ t xs, Valid h t xs ∧ (run 0 h t 0 (2^h)).cost = 2^h-1 := by
  suffices pos : ∀ k, ∃ t xs, Valid (k+1) t xs ∧ 0 ∈ xs ∧ 1 ∈ xs ∧
      ∀ j, 2^(k+1) ≤ j → (run 0 (k+1) t 0 j).cost = 2^(k+1)-1 by
    cases h with
    | zero => exact ⟨.leaf 0,[0],.leaf,rfl⟩
    | succ h =>
      obtain ⟨t,xs,v,_,_,eq⟩ := pos h
      exact ⟨t,xs,v,eq _ le_rfl⟩
  intro k
  induction k with
  | zero =>
    refine ⟨join (.leaf 0) (.leaf 1),[0,1],Valid.leaf.join Valid.leaf,by decide,by decide,?_⟩
    intro j full
    rw [run, ite_eq_right (by omega), ite_eq_right (by
      have : (info (join (.leaf 0) (.leaf 1))).next = 1 := rfl
      omega)]
    rfl
  | succ k ih =>
    obtain ⟨t,xs,v,zero,one,eq⟩ := ih
    refine ⟨join t t,xs ++ xs,v.join v,List.mem_append.mpr (.inl zero),
      List.mem_append.mpr (.inl one),?_⟩
    intro j full
    rw [duplicate_cost v zero one j full]
    rw [Nat.pow_succ] at full ⊢
    have := Nat.two_pow_pos (k+1)
    rw [eq j (by omega), eq _ (by omega)]
    omega

structure Request where
  cap : ℕ
  first : ℕ
  past : ℕ

def batch (h : ℕ) (t : Tree) : List Request → Measured Event (Tree × List ℕ)
  | [] => .pure (t,[])
  | q::qs =>
    (run q.cap h t q.first q.past).bind fun a =>
    (batch h a.1 qs).map fun b => (b.1, a.2 :: b.2)

def simulate (xs : List ℕ) : List Request → List ℕ × List ℕ
  | [] => (xs,[])
  | q::qs =>
    let z := simulate (edit q.cap q.first q.past xs) qs
    (z.1, ((xs.take q.past).drop q.first).sum :: z.2)

theorem Valid.batch_amortized (v : Valid h t xs) (qs : List Request) :
    let z := batch h t qs
    let ref := simulate xs qs
    Valid h z.value.1 ref.1 ∧ z.value.2 = ref.2 ∧
    z.cost + potential h ref.1 ≤ potential h xs + qs.length * (2 * (2*h-1)) := by
  induction qs generalizing t xs with
  | nil => exact ⟨v,rfl,by simp [batch, simulate, Measured.pure]⟩
  | cons q qs ih =>
    obtain ⟨ed,sum⟩ := v.correct q.cap q.first q.past
    obtain ⟨ok,val,cost⟩ := ih ed
    have here := v.amortized q.cap q.first q.past
    have := (boundary_worst h).1 q.first q.past
    simp only [simulate, batch, Measured.bind, Measured.map, List.length_cons, Nat.succ_mul qs.length]
    exact ⟨ok,congrArg₂ List.cons sum val,by omega⟩

theorem Valid.batch_spec (v : Valid h t xs) (qs : List Request) :
    (batch h t qs).Ensures (h * 2^h + qs.length * (2 * (2*h-1)) - (2^h-1))
      (fun z => Valid h z.1 (simulate xs qs).1 ∧ z.2 = (simulate xs qs).2) := by
  obtain ⟨ok,val,cost⟩ := v.batch_amortized qs
  have top := potential_le h xs
  rw [v.length] at top
  have := ok.potential_ge
  exact ⟨by omega,ok,val⟩

end AlgorithmAnalysis.Beats
