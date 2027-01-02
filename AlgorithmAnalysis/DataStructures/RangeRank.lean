module
public import AlgorithmAnalysis.DataStructures.LiveRanks

/-!
# Selection by a binary value partition

A range index restricts a query to the lower or upper half of the
key universe. The number of requested items in the lower half determines
the branch and the rank in that branch. The upper half is translated
to zero before recursion. The rank counts repeated values separately.
-/

@[expose] public section
namespace AlgorithmAnalysis.RangeRank
open LiveRanks Measured

def low (m : ℕ) (xs : List ℕ) := xs.filter (· < m)
def high (m : ℕ) (xs : List ℕ) := (xs.filter (m ≤ ·)).map (· - m)

theorem low_append (m : ℕ) (xs ys : List ℕ) :
    low m (xs++ys) = low m xs ++ low m ys := List.filter_append _ _

theorem high_append (m : ℕ) (xs ys : List ℕ) :
    high m (xs++ys) = high m xs ++ high m ys := by simp [high]

theorem lengths (m : ℕ) (xs : List ℕ) :
    (low m xs).length + (high m xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [low,high,List.length_map,List.filter_cons,decide_eq_true_eq,List.length_cons] at *
    by_cases h : a < m
    · simp only [ite_eq_left h,ite_eq_right (not_le_of_gt h),List.length_cons]; omega
    · simp only [ite_eq_right h,ite_eq_left (le_of_not_gt h),List.length_cons]; omega

theorem before (xs : List ℕ) {m i : ℕ} (h : i ≤ m) : below xs i = below (low m xs) i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [low,below,List.countP_cons,List.filter_cons,decide_eq_true_eq] at *
    by_cases h : a < m
    · simp only [ite_eq_left h,List.countP_cons,decide_eq_true_eq,ih]
    · simp only [ite_eq_right h,ite_eq_right (show ¬a < i by omega),Nat.add_zero,ih]

theorem after (xs : List ℕ) (m i : ℕ) :
    below xs (m+i) = (low m xs).length + below (high m xs) i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [low,high,below,List.countP_cons,List.filter_cons,decide_eq_true_eq] at *
    by_cases h : a < m
    · simp only [ite_eq_left h,ite_eq_right (not_le_of_gt h),List.length_cons]
      split <;> omega
    · simp only [ite_eq_right h,ite_eq_left (le_of_not_gt h),List.map_cons,
        List.countP_cons,decide_eq_true_eq]
      split_ifs <;> omega

def Bounded (h : ℕ) (xs : List ℕ) := ∀ x ∈ xs, x < 2^h

theorem low_bound (h : ℕ) (xs : List ℕ) : Bounded h (low (2^h) xs) :=
  fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2

theorem Bounded.high_bound {h xs} (b : Bounded (h+1) xs) : Bounded h (high (2^h) xs) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have := b _ (List.mem_filter.mp hy).1
  rw [Nat.pow_succ] at this
  omega

/-- Rank `k` is zero-based. The prefix test determines the selected
value even when a tie straddles the requested position. -/
def Selects (xs : List ℕ) (k v : ℕ) : Prop := ∀ i, below xs i ≤ k ↔ i ≤ v

theorem Selects.unique {xs : List ℕ} {k v w : ℕ}
    (a : Selects xs k v) (b : Selects xs k w) : v = w :=
  le_antisymm ((b v).mp ((a v).mpr le_rfl)) ((a w).mp ((b w).mpr le_rfl))

theorem Selects.lookup {xs ys : List ℕ} {k v : ℕ} (r : Selects xs k v)
    (p : ys.Perm xs) (sorted : ys.Pairwise (· ≤ ·)) (hk : k < ys.length) :
    v = ys[k] := by
  apply r.unique
  intro j
  rw [← below_iff sorted hk j]
  unfold below
  rw [p.countP_eq]

theorem left {xs : List ℕ} {m k v : ℕ} (lt : k < (low m xs).length)
    (r : Selects (low m xs) k v) : Selects xs k v := by
  have lim : v < m := by
    have a := r m
    rw [below_all (xs:=low m xs) (n:=m) (fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2)] at a
    omega
  intro i
  rcases le_total i m with le|le
  · rw [before xs le,r]
  · have := after xs m (i-m)
    rw [Nat.add_sub_of_le le] at this
    omega

theorem right {xs : List ℕ} {m k v : ℕ} (le : (low m xs).length ≤ k)
    (r : Selects (high m xs) (k-(low m xs).length) v) : Selects xs k (m+v) := by
  intro i
  rcases le_total i m with h|h
  · rw [before xs h]
    have : below (low m xs) i ≤ (low m xs).length := List.countP_le_length
    omega
  · have e := after xs m (i-m)
    rw [Nat.add_sub_of_le h] at e
    have := r (i-m)
    omega

inductive Probe | partition

variable {σ : Type} (split : σ → ℕ × σ × σ)

def descend : ℕ → σ → ℕ → Measured Probe ℕ
  | 0, _, _ => .pure 0
  | h+1,s,k =>
    let (a,u,v) := split s
    (Measured.pay Probe 1).bind fun _ =>
      if k < a then descend h u k
      else (descend h v (k-a)).map (2^h + ·)

theorem descend_spec (P : σ → ℕ → List ℕ → Prop)
    (step : ∀ s h xs, P s (h+1) xs →
      (split s).1 = (low (2^h) xs).length ∧
      P (split s).2.1 h (low (2^h) xs) ∧ P (split s).2.2 h (high (2^h) xs))
    {s : σ} {h : ℕ} {xs : List ℕ} (ok : P s h xs) (bound : Bounded h xs)
    {k : ℕ} (hk : k < xs.length) :
    let z := descend split h s k
    Selects xs k z.value ∧ z.cost = h := by
  induction h generalizing s xs k with
  | zero =>
    refine ⟨fun j => ?_,rfl⟩
    by_cases h : j = 0
    · subst j; simp [below]
    · rw [below_all (n:=j) (xs:=xs) (fun x hx => by
        have := bound x hx; rw [Nat.pow_zero] at this; omega)]
      simp [descend,Measured.pure]; omega
  | succ h ih =>
    obtain ⟨a,u,v⟩ := step s h xs ok
    rw [descend]
    generalize hv : split s = e at *
    obtain ⟨c,l,r⟩ := e
    dsimp only [Measured.bind,Measured.pay] at *
    subst c
    split
    next lt =>
      obtain ⟨f,d⟩ := ih u (low_bound h xs) lt
      exact ⟨left lt f,by omega⟩
    next ge =>
      have size := lengths (2^h) xs
      obtain ⟨f,d⟩ := ih v bound.high_bound
        (show k - (low (2^h) xs).length < (high (2^h) xs).length by omega)
      exact ⟨right (le_of_not_gt ge) f, by dsimp only [Measured.map]; omega⟩

def slice (xs : List ℕ) (l r : ℕ) := (xs.take r).drop l

theorem partition {xs : List ℕ} {l r : ℕ} (le : l ≤ r) :
    xs.take l ++ slice xs l r = xs.take r := by
  have h := List.take_append_drop l (xs.take r)
  rw [List.take_take,min_eq_left le] at h
  exact h

theorem Bounded.slice_bound {h xs} (b : Bounded h xs) (l r : ℕ) : Bounded h (slice xs l r) :=
  fun _ ha => b _ (List.mem_of_mem_take (List.mem_of_mem_drop ha))

theorem slice_length {xs : List ℕ} {r : ℕ} (le : r ≤ xs.length) (l : ℕ) :
    (slice xs l r).length = r-l := by rw [slice,List.length_drop,List.length_take_of_le le]

end AlgorithmAnalysis.RangeRank
