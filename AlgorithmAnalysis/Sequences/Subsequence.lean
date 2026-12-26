module
public import AlgorithmAnalysis.Sequences.Boundary
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Pairwise

/-!
# Longest strictly increasing subsequence by minimal tails

The search compares keys. List access, replacement and copying are unpriced.
-/

@[expose] public section
namespace AlgorithmAnalysis.Subsequence
open Boundary
variable {α : Type} [LinearOrder α]

def lower (x : α) (a : List α) (i : ℕ) : Bool :=
  match a[i]? with
  | none => true
  | some y => decide (x ≤ y)

def put (x : α) : ℕ → List α → List α
  | _, [] => [x]
  | 0, _::a => x::a
  | i+1, y::a => y::put x i a

def step (a : List α) (x : α) :=
  (binary (lower x a) 0 a.length).map fun i => put x i a

def tails (xs : List α) : Measured Probe (List α) :=
  xs.foldl (fun a x => a.bind (step · x)) (.pure [])

def lis (xs : List α) := (tails xs).map List.length

def Realizable (xs : List α) (k : ℕ) (b : α) :=
  ∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧
    ys.length = k+1 ∧ ∀ y ∈ ys, y ≤ b

def Minimal (xs a : List α) :=
  a.Pairwise (· < ·) ∧ ∀ k b, Realizable xs k b ↔ ∃ y, a[k]? = some y ∧ y ≤ b

def bound : ℕ → ℕ
  | 0 => 0
  | n+1 => bound n + Nat.clog 2 (n+1)

/-- A candidate of length `k` that can be extended by `x`. The
length here is the number of entries before appending the new key. -/
def Extendible (xs : List α) (k : ℕ) (x : α) :=
  ∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧
    ys.length = k ∧ ∀ y ∈ ys, y < x

section
variable {xs a : List α} {i j k : ℕ} {x y b : α}

theorem realizable_append :
    Realizable (xs ++ [x]) k b ↔ Realizable xs k b ∨ x ≤ b ∧ Extendible xs k x := by
  constructor
  · rintro ⟨zs, sub, strict, len, bounded⟩
    obtain ⟨ys, ws, rfl, prev, last⟩ := List.sublist_append_iff.mp sub
    rcases List.sublist_singleton.mp last with rfl | rfl
    · simp only [List.append_nil] at strict len bounded
      exact .inl ⟨ys, prev, strict, len, bounded⟩
    · obtain ⟨order, _, less⟩ := List.pairwise_append.mp strict
      exact .inr ⟨bounded x (by simp), ys, prev, order, by simpa using len,
        fun y hy => less y hy x List.mem_cons_self⟩
  · rintro (⟨ys, sub, strict, len, bounded⟩ | ⟨le, ys, sub, strict, len, less⟩)
    · exact ⟨ys, sub.trans (List.sublist_append_left _ _), strict, len, bounded⟩
    · refine ⟨ys ++ [x], sub.append_right _, List.pairwise_append.mpr ⟨strict, by simp, ?_⟩,
        by simp [len], ?_⟩
      · intro z hz w hw
        rw [List.mem_singleton.mp hw]
        exact less _ hz
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact (less z hz).le.trans le
        · exact (List.mem_singleton.mp hz).trans_le le

theorem has_max {ys : List α} (strict : ys.Pairwise (· < ·)) (positive : 0 < ys.length) :
    ∃ b ∈ ys, ∀ y ∈ ys, y ≤ b := by
  rcases List.eq_nil_or_concat ys with rfl | ⟨zs, b, eq⟩
  · contradiction
  rw [eq, List.concat_eq_append] at strict ⊢
  refine ⟨b, by simp, ?_⟩
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact ((List.pairwise_append.mp strict).2.2 y hy b List.mem_cons_self).le
  · exact (List.mem_singleton.mp hy).le

theorem extendible_succ :
    Extendible xs (k+1) x ↔ ∃ b, b < x ∧ Realizable xs k b := by
  constructor
  · rintro ⟨ys, sub, strict, len, less⟩
    obtain ⟨b, hb, maxB⟩ := has_max strict (by omega)
    exact ⟨b, less _ hb, ys, sub, strict, len, maxB⟩
  · rintro ⟨b, lt, ys, sub, strict, len, bounded⟩
    exact ⟨ys, sub, strict, len, fun y hy => (bounded y hy).trans_lt lt⟩

/-- Attainability and minimality force strict order between successive
lengths. A longer witness has a strictly smaller key at every earlier
position. -/
theorem strict_of_minima
    (rep : ∀ k b, Realizable xs k b ↔ ∃ y, a[k]? = some y ∧ y ≤ b) :
    a.Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  obtain ⟨ys, sub, strict, len, bounded⟩ := (rep j a[j]).mpr
    ⟨_, List.getElem?_eq_getElem hj, le_rfl⟩
  have before : i < ys.length := by omega
  have last : j < ys.length := by omega
  have shorter : Realizable xs i ys[i] := by
    have take := List.take_sublist (i+1) ys
    refine ⟨ys.take (i+1), take.trans sub, strict.sublist take, by simp [len]; omega, ?_⟩
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_take]
    have bound : r ≤ i := by rw [List.length_take] at hr; omega
    rcases bound.eq_or_lt with rfl | earlier
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp strict r i _ _ earlier).le
  obtain ⟨y, atI, le⟩ := (rep _ _).mp shorter
  rw [List.getElem?_eq_getElem hi] at atI
  obtain rfl := Option.some.inj atI
  exact le.trans_lt ((List.pairwise_iff_getElem.mp strict _ _ before last lt).trans_le
    (bounded _ (List.getElem_mem last)))

theorem lower_false :
    lower x a k = false ↔ ∃ y, a[k]? = some y ∧ y < x := by
  cases h : a[k]? <;> simp [lower, h]

theorem lower_mono (order : a.Pairwise (· < ·)) (x : α) : Monotone (lower x a) := by
  intro i j le
  apply Bool.le_iff_imp.mpr
  intro hit
  by_cases hj : j < a.length
  · rcases le.eq_or_lt with rfl | lt
    · exact hit
    have hi := lt.trans hj
    simp only [lower, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      decide_eq_true_eq] at hit ⊢
    exact hit.trans (List.pairwise_iff_getElem.mp order i j hi hj lt).le
  simp [lower, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem cut_iff (order : a.Pairwise (· < ·))
    (cut : First (lower x a) 0 a.length i) :
    lower x a k = false ↔ k < i := by
  obtain ⟨_, bound, miss, hit⟩ := cut
  rw [Nat.zero_add] at bound hit
  refine ⟨?_, miss _ (Nat.zero_le _)⟩
  intro absent
  by_contra! ge
  have atCut : lower x a i = true := by
    rcases bound.eq_or_lt with rfl | lt
    · simp [lower]
    · exact hit lt
  exact Bool.eq_false_iff.mp absent (Bool.le_iff_imp.mp (lower_mono order x ge) atCut)

theorem extendible_iff (h : Minimal xs a) (cut : First (lower x a) 0 a.length i) :
    Extendible xs k x ↔ k ≤ i := by
  cases k with
  | zero => exact iff_of_true ⟨[], List.nil_sublist _, by simp⟩ (Nat.zero_le _)
  | succ k =>
    change Extendible xs (k+1) x ↔ k < i
    rw [extendible_succ, ← cut_iff h.1 cut, lower_false]
    constructor
    · rintro ⟨b, lt, ok⟩
      obtain ⟨y, atK, le⟩ := (h.2 _ _).mp ok
      exact ⟨y, atK, le.trans_lt lt⟩
    · rintro ⟨y, atK, lt⟩
      exact ⟨y, lt, (h.2 _ _).mpr ⟨y, atK, le_rfl⟩⟩

omit [LinearOrder α] in
theorem get_put (x : α) (a : List α) (i k : ℕ) (bound : i ≤ a.length) :
    (put x i a)[k]? = if k = i then some x else a[k]? := by
  induction a generalizing i k with
  | nil =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero bound
    cases k <;> simp [put]
  | cons y ys ih =>
    cases i with
    | zero => cases k <;> simp [put]
    | succ i =>
      cases k with
      | zero => simp [put]
      | succ k => simp [put, ih i k (Nat.le_of_succ_le_succ bound)]

theorem Minimal.update (h : Minimal xs a) (cut : First (lower x a) 0 a.length i) :
    Minimal (xs ++ [x]) (put x i a) := by
  have bound : i ≤ a.length := by simpa using cut.2.1
  suffices ∀ k b, Realizable (xs ++ [x]) k b ↔ ∃ y, (put x i a)[k]? = some y ∧ y ≤ b from
    ⟨strict_of_minima this, this⟩
  intro k b
  rw [realizable_append, h.2, extendible_iff h cut, get_put _ _ _ _ bound]
  rcases lt_trichotomy k i with lt | rfl | gt
  · rw [ite_eq_right lt.ne]
    refine ⟨?_, Or.inl⟩
    rintro (old | ⟨le, _⟩)
    · exact old
    obtain ⟨y, atK, before⟩ := lower_false.mp ((cut_iff h.1 cut).mpr lt)
    exact ⟨y, atK, before.le.trans le⟩
  · simp only [ite_true, le_refl, and_true, Option.some.injEq]
    refine ⟨?_, fun ⟨_, eq, ok⟩ => .inr (eq.trans_le ok)⟩
    rintro (⟨y, atK, le⟩ | ok)
    · have xy : x ≤ y := le_of_not_gt fun small =>
        (lt_irrefl _) ((cut_iff h.1 cut).mp (lower_false.mpr ⟨y, atK, small⟩))
      exact ⟨_, rfl, xy.trans le⟩
    · exact ⟨_, rfl, ok⟩
  · simp [gt.ne', gt.not_ge]

theorem Minimal.witness (h : Minimal xs a) :
    ∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = a.length := by
  cases n : a.length with
  | zero => exact ⟨[], List.nil_sublist _, by simp⟩
  | succ k =>
    have hk : k < a.length := by omega
    obtain ⟨ys, sub, strict, len, _⟩ := (h.2 k a[k]).mpr
      ⟨_, List.getElem?_eq_getElem hk, le_rfl⟩
    exact ⟨ys, sub, strict, len⟩

theorem Minimal.length_le (h : Minimal xs a) : a.length ≤ xs.length := by
  obtain ⟨ys, sub, _, len⟩ := h.witness
  exact len.symm.trans_le sub.length_le

theorem Minimal.longest (h : Minimal xs a) (zs : List α) (sub : zs.Sublist xs)
    (strict : zs.Pairwise (· < ·)) : zs.length ≤ a.length := by
  cases n : zs.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨b, _, maximum⟩ := has_max strict (by omega)
    have feasible : Realizable xs k b := ⟨zs, sub, strict, n, maximum⟩
    obtain ⟨y, atK, _⟩ := (h.2 k b).mp feasible
    exact (List.getElem?_eq_some_iff.mp atK).choose

end

theorem step_spec (a xs : List α) (h : Minimal xs a) (x : α) :
    (step a x).Ensures (Nat.clog 2 (a.length+1)) (Minimal (xs ++ [x])) := by
  have search := binary_spec (lower_mono h.1 x) 0 a.length
  exact ⟨search.1, h.update search.2⟩

theorem tails_append (xs : List α) (x : α) :
    tails (xs ++ [x]) = (tails xs).bind (step · x) := by
  simp [tails, List.foldl_append]

theorem tails_spec (xs : List α) :
    (tails xs).Ensures (bound xs.length) (Minimal xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [tails, Measured.pure, Measured.Ensures, bound, Minimal, Realizable,
      List.sublist_nil]
  | append_singleton xs x ih =>
    rw [tails_append, List.length_append, List.length_singleton, bound]
    have next := step_spec _ _ ih.2 x
    exact ⟨Nat.add_le_add ih.1
      (next.1.trans (Nat.clog_mono_right _ (Nat.succ_le_succ ih.2.length_le))), next.2⟩

theorem lis_spec (xs : List α) :
    let r := (lis xs).value
    (∃ ys : List α, ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = r) ∧
    ∀ zs : List α, zs.Sublist xs → zs.Pairwise (· < ·) → zs.length ≤ r := by
  have h := (tails_spec xs).2
  exact ⟨h.witness, h.longest⟩

theorem bound_le (n : ℕ) : bound n ≤ n * Nat.clog 2 n := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    rw [bound, Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.le_succ n))))
      le_rfl

theorem lis_bound (xs : List α) :
    (lis xs).cost ≤ xs.length * Nat.clog 2 xs.length := by
  exact (tails_spec xs).1.trans (bound_le _)

/-! ## Exact comparison costs -/

/-- The rightmost branch has maximum depth. Its final query may return
either answer, so an equal last key has the same cost as a larger key. -/
theorem right_cost (p : ℕ → Bool) (s n : ℕ)
    (miss : ∀ i, s ≤ i → i+1 < s+n → p i = false) :
    (binary p s n).cost = Nat.clog 2 (n+1) := by
  rw [← binaryTree_run]
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    match n with
    | 0 => simp [binaryTree, Tree.run, Measured.pure]
    | 1 =>
      rw [binaryTree]
      change ((Tree.ask s (binaryTree s 0) (binaryTree (s+1) 0)).run p).cost = _
      rw [binaryTree, binaryTree]
      cases e : p s <;> simp [Tree.run, Measured.bind, e, Measured.pure] <;> decide
    | n+2 =>
      let m := n+1
      have charge := ih (m-m/2) (by dsimp [m]; omega) (s+m/2+1)
        (fun i lo hi => miss i (by omega) (by dsimp [m] at *; omega))
      change ((binaryTree s (m+1)).run p).cost = Nat.clog 2 (m+1+1)
      rw [binaryTree]
      have absent : p (s+m/2) = false := miss _ (by omega) (by dsimp [m]; omega)
      simp only [Tree.run, Measured.bind, absent, Bool.false_eq_true, ite_false, charge]
      rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < m+1+1), Nat.add_comm 1]
      congr 2
      omega

omit [LinearOrder α] in
theorem put_end (x : α) (a : List α) : put x a.length a = a ++ [x] := by
  induction a with
  | nil => rfl
  | cons y ys ih => simp [put, ih]

theorem step_increasing (xs : List α) (x : α) (h : (xs ++ [x]).Pairwise (· < ·)) :
    step xs x = ⟨xs ++ [x], Nat.clog 2 (xs.length+1)⟩ := by
  obtain ⟨strict, _, lt⟩ := List.pairwise_append.mp h
  have miss (i : ℕ) (hi : i < xs.length) : lower x xs i = false :=
    lower_false.mpr ⟨_, List.getElem?_eq_getElem hi,
      lt _ (List.getElem_mem hi) _ List.mem_cons_self⟩
  have out := (binary_spec (lower_mono strict x) 0 xs.length).2.unique
    (show First (lower x xs) 0 xs.length xs.length from
      ⟨by omega, by omega, fun i _ hi => miss i hi, by intro; omega⟩)
  have paid := right_cost (lower x xs) 0 xs.length (fun i _ hi => miss i (by omega))
  simp only [step, Measured.map, out, paid, put_end]

theorem increasing (xs : List α) (h : xs.Pairwise (· < ·)) :
    (tails xs).value = xs ∧ (lis xs).cost = bound xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨table, cost⟩ := ih (List.pairwise_append.mp h).1
    change (tails xs).cost = _ at cost
    simp only [lis, tails_append, Measured.bind, Measured.map, table, cost,
      step_increasing xs x h, List.length_append, List.length_singleton, bound, and_self]

theorem step_nil (x : α) : step [] x = ⟨[x], 0⟩ := by
  rw [step, ← binaryTree_run, List.length_nil, binaryTree]
  rfl

theorem step_singleton (x y : α) (small : x ≤ y) : step [y] x = ⟨[x], 1⟩ := by
  have shape : binaryTree 0 1 = .ask 0 (.answer 0) (.answer 1) := by
    rw [binaryTree]
    change Tree.ask 0 (binaryTree 0 0) (binaryTree 1 0) = _
    rw [binaryTree, binaryTree]
  rw [step, ← binaryTree_run, List.length_singleton, shape]
  simp [Tree.run, lower, small, Measured.map, Measured.bind, Measured.pure, put]

theorem decreasing_tails (xs : List α) (h : xs.Pairwise (· ≥ ·)) :
    (tails xs).cost = xs.length - 1 ∧
    ((xs = [] ∧ (tails xs).value = []) ∨ ∃ y ∈ xs, (tails xs).value = [y]) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | append_singleton xs x ih =>
    obtain ⟨order, _, ge⟩ := List.pairwise_append.mp h
    obtain ⟨cost, prev⟩ := ih order
    rcases prev with ⟨rfl, table⟩ | ⟨y, hy, table⟩
    · rw [tails_append]
      simp [Measured.bind, table, cost, step_nil]
    · have small : x ≤ y := ge _ hy _ List.mem_cons_self
      have len := List.length_pos_of_mem hy
      simp only [tails_append, Measured.bind, table, step_singleton x y small, cost,
        List.length_append, List.length_singleton]
      exact ⟨by omega, .inr ⟨x, by simp, rfl⟩⟩

theorem decreasing (xs : List α) (h : xs.Pairwise (· ≥ ·)) :
    (lis xs).cost = xs.length - 1 ∧ (lis xs).value = min 1 xs.length := by
  obtain ⟨cost, table⟩ := decreasing_tails xs h
  refine ⟨cost, ?_⟩
  change (tails xs).value.length = _
  rcases table with ⟨rfl, h⟩ | ⟨y, hy, h⟩
  · simp [h]
  · rw [h, min_eq_left (List.length_pos_of_mem hy), List.length_singleton]

theorem lis_mono {xs ys : List α} (sub : xs.Sublist ys) :
    (lis xs).value ≤ (lis ys).value := by
  obtain ⟨ws, before, order, eq⟩ := (lis_spec xs).1
  exact eq.symm.trans_le ((lis_spec ys).2 ws (before.trans sub) order)

/-- The number of tails used for each search never exceeds the length
of the final longest subsequence. -/
theorem lis_output_bound (xs : List α) :
    (lis xs).cost ≤ xs.length * Nat.clog 2 ((lis xs).value+1) := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton xs x ih =>
    have mono := Nat.clog_mono_right 2
      (Nat.succ_le_succ (lis_mono (List.sublist_append_left xs [x])))
    rw [List.length_append, List.length_singleton, Nat.succ_mul]
    change (tails _).cost ≤ _
    rw [tails_append]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ mono))
      ((step_spec _ _ (tails_spec xs).2 x).1.trans mono)

/-! ## Extremal comparison counts for a fixed LIS length -/

omit [LinearOrder α] in
theorem put_length (x : α) (a : List α) (i : ℕ) (hi : i < a.length) :
    (put x i a).length = a.length := by
  induction a generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => simp [put, ih i (Nat.lt_of_succ_lt_succ hi)]

/-- Length increases cost the full search budget. Replacements cost
at least one comparison and at most the same budget. -/
theorem step_cases (a : List α) (order : a.Pairwise (· < ·)) (x : α) :
    let r := step a x
    (r.value.length = a.length+1 ∧ r.cost = Nat.clog 2 (a.length+1)) ∨
    (r.value.length = a.length ∧ 1 ≤ r.cost ∧ r.cost ≤ Nat.clog 2 (a.length+1)) := by
  obtain ⟨upper, cut⟩ := binary_spec (lower_mono order x) 0 a.length
  have le : (binary (lower x a) 0 a.length).value ≤ a.length := by simpa using cut.2.1
  rcases le.eq_or_lt with eq | lt
  · left
    have paid := right_cost (lower x a) 0 a.length (fun i lo hi =>
      cut.2.2.1 i lo (by omega))
    simp [step, Measured.map, eq, paid, put_end]
  · refine .inr ⟨put_length x a _ lt, ?_, upper⟩
    rw [step, ← binaryTree_run]
    cases len : a.length with
    | zero => omega
    | succ n =>
      rw [binaryTree]
      simp [Measured.map, Tree.run, Measured.bind]

/-- A length increase from `k` to `k+1` pays exactly `clog 2 (k+1)`.
The remaining searches have a table of length at most the final length. -/
theorem lis_fixed (xs : List α) :
    let n := xs.length
    let k := (lis xs).value
    bound k + (n-k) ≤ (lis xs).cost ∧
    (lis xs).cost ≤ bound k + (n-k) * Nat.clog 2 (k+1) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | append_singleton xs x ih =>
    have minimal := (tails_spec xs).2
    have le := minimal.length_le
    simp only [lis, tails_append, Measured.bind, Measured.map, List.length_append,
      List.length_singleton] at ih ⊢
    rcases step_cases _ minimal.1 x with ⟨grow, spent⟩ | ⟨same, low, high⟩
    · rw [grow, spent, bound, Nat.add_sub_add_right]
      have mono := Nat.clog_mono_right 2
        (show (tails xs).value.length+1 ≤ (tails xs).value.length+1+1 by omega)
      have mul := Nat.mul_le_mul_left (xs.length-(tails xs).value.length) mono
      omega
    · rw [same, show xs.length+1-(tails xs).value.length =
        xs.length-(tails xs).value.length+1 by omega, Nat.succ_mul]
      omega

theorem lis_lower (xs : List α) : xs.length - 1 ≤ (lis xs).cost := by
  have base (k : ℕ) : k-1 ≤ bound k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [bound]
      by_cases h : k = 0
      · subst k
        exact Nat.zero_le _
      have pos : 0 < Nat.clog 2 (k+1) := Nat.clog_pos (by decide) (by omega)
      omega
  exact le_trans (by have := base (lis xs).value; omega) (lis_fixed xs).1

/-- Repetitions of the least key before an increasing sequence attain
the lower bound for that input length and LIS length. -/
theorem repeat_first (x : α) (xs : List α) (h : (x::xs).Pairwise (· < ·)) (m : ℕ) :
    tails (List.replicate m x ++ x::xs) = ⟨x::xs, bound (x::xs).length + m⟩ := by
  induction xs using List.reverseRecOn with
  | nil =>
    induction m with
    | zero => simp [tails, Measured.bind, Measured.pure, step_nil, bound]
    | succ m ih =>
      rw [List.replicate_succ', tails_append, ih]
      simp [Measured.bind, step_singleton, Nat.add_assoc]
  | append_singleton xs y ih =>
    rw [← List.cons_append] at h ⊢
    rw [← List.append_assoc, tails_append, ih (List.pairwise_append.mp h).1]
    simp only [Measured.bind, step_increasing _ _ h, List.length_append, List.length_singleton,
      bound]
    congr 1
    omega

omit [LinearOrder α] in
theorem put_last (x : α) (xs : List α) :
    put x xs.length (xs ++ [x]) = xs ++ [x] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [put, ih]

theorem step_repeat (xs : List α) (x : α) (h : (xs ++ [x]).Pairwise (· < ·)) :
    step (xs ++ [x]) x = ⟨xs ++ [x], Nat.clog 2 ((xs ++ [x]).length+1)⟩ := by
  have miss (i : ℕ) (hi : i < xs.length) : lower x (xs ++ [x]) i = false := by
    rw [lower_false, List.getElem?_append_left hi]
    exact ⟨_, List.getElem?_eq_getElem hi,
      (List.pairwise_append.mp h).2.2 _ (List.getElem_mem hi) _ List.mem_cons_self⟩
  have out := (binary_spec (lower_mono h x) 0 (xs ++ [x]).length).2.unique
    (show First (lower x (xs ++ [x])) 0 (xs ++ [x]).length xs.length from
      ⟨by omega, by simp, fun i _ hi => miss i hi, by simp [lower]⟩)
  have paid := right_cost (lower x (xs ++ [x])) 0 (xs ++ [x]).length (by
    intro i _ hi
    apply miss
    simp at hi
    exact hi)
  simp only [step, Measured.map, out, paid, put_last]

/-- Repetitions of the greatest key after an increasing sequence attain
the upper bound for that input length and LIS length. -/
theorem repeat_last (xs : List α) (x : α) (h : (xs ++ [x]).Pairwise (· < ·)) (m : ℕ) :
    tails ((xs ++ [x]) ++ List.replicate m x) =
      ⟨xs ++ [x], bound (xs ++ [x]).length + m * Nat.clog 2 ((xs ++ [x]).length+1)⟩ := by
  induction m with
  | zero =>
    obtain ⟨table, spent⟩ := increasing _ h
    change (tails _).cost = _ at spent
    simp only [List.replicate_zero, List.append_nil, Nat.zero_mul, Nat.add_zero]
    exact congrArg₂ Measured.mk table spent
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, tails_append, ih]
    simp [Measured.bind, step_repeat _ _ h, Nat.succ_mul, Nat.add_assoc]

end AlgorithmAnalysis.Subsequence
