module
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Shellsort

An insertion with offset `h` moves along positions spaced `h + 1` apart.
`sortWith` accepts preliminary gaps and ends with ordinary insertion sort.
The charge counts key comparisons. In this list representation it excludes
the cost of walking across the intervening keys.
-/

@[expose] public section
namespace AlgorithmAnalysis.ShellSort
open Measured AlgorithmAnalysis.Ordering
variable {α : Type} [LinearOrder α]

def Gapped (h : ℕ) (xs : List α) : Prop :=
  ∀ (i : ℕ) (a b : α), xs[i]? = some a → xs[i + (h + 1)]? = some b → a ≤ b

variable {h : ℕ} {xs : List α}

theorem Gapped.drop (s : Gapped h xs) (k : ℕ) : Gapped h (xs.drop k) := by
  intro i a b u v
  rw [List.getElem?_drop] at u v
  rw [← Nat.add_assoc] at v
  exact s _ _ _ u v

theorem Gapped.cons (s : Gapped h xs) (x : α) (first : ∀ a, xs[h]? = some a → x ≤ a) :
    Gapped h (x :: xs) := by
  intro i a b u v
  cases i with
  | zero =>
    simp at u
    subst a
    rw [Nat.zero_add, List.getElem?_cons_succ] at v
    exact first b v
  | succ i =>
    rw [Nat.succ_add, List.getElem?_cons_succ] at v
    exact s i a b u v

def insert (h : ℕ) (x : α) (xs : List α) : Measured Compare (List α) :=
  match _e : xs.drop h with
  | [] => Measured.pure (x :: xs)
  | y :: ys =>
    (pay Compare 1).bind fun _ =>
      if x ≤ y then Measured.pure (x :: xs)
      else (insert h x ys).map fun zs => y :: (xs.take h ++ zs)
termination_by xs.length
decreasing_by
  have len := congrArg List.length _e
  simp at len
  omega

structure Insertion (h : ℕ) (x : α) (xs : List α) (out : Measured Compare (List α)) : Prop where
  perm : out.value.Perm (x :: xs)
  sorted : Gapped h out.value
  head : ∀ a, out.value[0]? = some a → x = a ∨ xs[h]? = some a
  skip : ∀ i < h, out.value[i+1]? = xs[i]?
  bill : out.cost * (h + 1) ≤ xs.length

private theorem unchanged (s : Gapped h xs) (x : α) (price : ℕ)
    (first : ∀ a, xs[h]? = some a → x ≤ a) (c : price * (h + 1) ≤ xs.length) :
    Insertion h x xs ⟨x :: xs, price⟩ :=
  ⟨.refl _, s.cons x first, fun _ e => .inl (Option.some.inj e), fun _ _ => rfl, c⟩

private theorem stitch {x y : α} {ys : List α} {out : Measured Compare (List α)}
    (s : Gapped h xs) (e : xs.drop h = y :: ys) (hy : y ≤ x)
    (ih : Insertion h x ys out) :
    Insertion h x xs ⟨y :: (xs.take h ++ out.value), 1 + out.cost⟩ := by
  have split : xs.take h ++ y :: ys = xs := by rw [← e, List.take_append_drop]
  have len := congrArg List.length e
  simp at len
  have size : (xs.take h).length = h := by rw [List.length_take, min_eq_left (by omega)]
  have idx (i : ℕ) : xs[h+i]? = (y :: ys)[i]? := by rw [← List.getElem?_drop, e]
  have yAt : xs[h]? = some y := idx 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (y :: (xs.take h ++ out.value)).Perm _
    apply (List.Perm.cons y (ih.perm.append_left (xs.take h))).trans
    conv => rhs; rw [← split]
    exact (List.Perm.cons y List.perm_middle).trans
      ((List.Perm.swap x y _).trans (List.Perm.cons x List.perm_middle.symm))
  · change Gapped h (y :: (xs.take h ++ out.value))
    apply Gapped.cons
    · intro i a b u v
      by_cases hi : i < h
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi] at u
        rw [List.getElem?_append_right (by omega), size,
          show i + (h+1) - h = i+1 by omega, ih.skip _ hi] at v
        exact s _ _ _ u (by rw [show i+(h+1) = h+(i+1) by omega, idx]; exact v)
      · rw [List.getElem?_append_right (by omega), size] at u v
        rw [show i + (h+1) - h = (i-h) + (h+1) by omega] at v
        exact ih.sorted _ _ _ u v
    · intro a u
      rw [List.getElem?_append_right (by omega), size, Nat.sub_self] at u
      rcases ih.head _ u with rfl | later
      · exact hy
      exact s _ _ _ yAt (by rw [idx]; exact later)
  · intro a ha
    exact .inr (yAt.trans ha)
  · intro i hi
    change (xs.take h ++ out.value)[i]? = _
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
  · change (1 + out.cost) * (h+1) ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    have := ih.bill
    omega

theorem insert_spec (h : ℕ) (x : α) (xs : List α) (s : Gapped h xs) :
    Insertion h x xs (insert h x xs) := by
  rw [insert]
  split
  next e =>
    have len := congrArg List.length e
    simp at len
    exact unchanged s x 0 (by simp [List.getElem?_eq_none (show xs.length ≤ h by omega)]) (by simp)
  next y ys e =>
    have len := congrArg List.length e
    simp at len
    simp only [Measured.bind, pay]
    split
    next hy =>
      apply unchanged s x 1
      · have atH : xs[h]? = some y := by
          have atZero : (xs.drop h)[0]? = some y := by rw [e]; rfl
          rwa [List.getElem?_drop] at atZero
        simpa [atH] using hy
      · simp; omega
    next hy =>
      have tail : Gapped h ys := by
        simpa [e] using (s.drop h).drop 1
      exact stitch s e (le_of_not_ge hy) (insert_spec h x ys tail)
termination_by xs.length
decreasing_by
  simp at len
  omega

def pass (h : ℕ) : List α → Measured Compare (List α)
  | [] => Measured.pure []
  | x :: tail => (pass h tail).bind (insert h x)

theorem pass_spec (h : ℕ) (xs : List α) :
    (pass h xs).value.Perm xs ∧ Gapped h (pass h xs).value ∧
    (pass h xs).cost * (h + 1) ≤ pairs xs.length := by
  induction xs with
  | nil =>
    refine ⟨.refl _, ?_, by simp [pass, Measured.pure]⟩
    intro i a b u
    change ([] : List α)[i]? = some a at u
    simp at u
  | cons x xs ih =>
    obtain ⟨p, g, c⟩ := ih
    have spec := insert_spec _ x _ g
    refine ⟨spec.perm.trans (p.cons _), spec.sorted, ?_⟩
    rw [pass, Measured.bind, List.length_cons, pairs_succ]
    simp only [Nat.add_mul]
    have u := spec.bill
    rw [p.length_eq] at u
    omega

/-- The zero gap, if supplied, denotes ordinary insertion. -/
def sortWith : List ℕ → List α → Measured Compare (List α)
  | [], ys => insertion ys
  | gap :: tail, ys => (pass (gap - 1) ys).bind (sortWith tail)

def budget (b : ℕ) : List ℕ → ℕ
  | [] => b
  | gap :: tail => b / (gap - 1 + 1) + budget b tail

theorem sortWith_spec (gaps : List ℕ) (xs : List α) :
    (sortWith gaps xs).Ensures (budget (pairs xs.length) gaps) (Ordered xs) := by
  induction gaps generalizing xs with
  | nil => exact insertion_spec _
  | cons gap gaps ih =>
    obtain ⟨p, _, c⟩ := pass_spec (gap - 1) xs
    obtain ⟨b, s⟩ := ih (pass (gap - 1) xs).value
    rw [p.length_eq] at b
    exact ⟨Nat.add_le_add ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr c) b, s.perm p⟩

def halving (n : ℕ) : List ℕ :=
  if n / 2 < 2 then [] else n / 2 :: halving (n / 2)
termination_by n
decreasing_by omega

theorem halving_budget (b n : ℕ) (hn : 2 ≤ n) :
    budget b (halving n) + 2 * (b / n) ≤ 2 * b := by
  have mul := Nat.div_mul_le_self b n
  rw [halving]
  split
  · rw [budget]
    have bound := Nat.mul_le_mul_left (b / n) (show 2 ≤ n by omega)
    rw [Nat.mul_comm _ 2] at bound
    omega
  · have ih := halving_budget b (n / 2) (by omega)
    have bound : 2 * (b / n) ≤ b / (n / 2) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [Nat.mul_comm 2, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (show 2 * (n / 2) ≤ n by omega)).trans mul
    rw [budget, Nat.sub_add_cancel (show 1 ≤ n / 2 by omega)]
    omega
termination_by n
decreasing_by omega

def sort (xs : List α) := sortWith (halving xs.length) xs

theorem sort_spec (xs : List α) :
    (sort xs).Ensures (2 * pairs xs.length) (Ordered xs) := by
  apply (sortWith_spec _ _).weaken _ (fun _ h => h)
  by_cases h : 2 ≤ xs.length
  · have := halving_budget (pairs xs.length) xs.length h
    omega
  · rw [halving, ite_eq_left (by omega), budget]
    omega

end AlgorithmAnalysis.ShellSort
