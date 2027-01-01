module
public import AlgorithmAnalysis.Sequences.Subsequence

/-!
# Reconstructing a longest strictly increasing subsequence

Each minimal tail carries the reversed chain that led to it. Replacing
a tail leaves the chains of larger ranks intact. A chain extension adds
a single list cell, so different chains can share a prefix. Charges count
the key comparisons in binary search. Storage and list access
are outside that count.
-/
@[expose] public section
namespace AlgorithmAnalysis.Increasing
open Subsequence Boundary
variable {α : Type}

abbrev Table (α : Type) := List (α × List α)
def keys (a : Table α) := a.map Prod.fst

def chain (a : Table α) : ℕ → List α
  | 0 => []
  | k+1 =>
    match a[k]? with
    | none => []
    | some (x, prev) => x :: prev

def update (a : Table α) (x : α) (i : ℕ) :=
  put (x, chain a i) i a

theorem keys_update (a : Table α) (x : α) (i : ℕ) (bound : i ≤ a.length) :
    keys (update a x i) = put x i (keys a) := by
  apply List.ext_getElem?
  intro k
  have size : i ≤ (keys a).length := by simpa [keys] using bound
  rw [get_put _ _ _ _ size]
  unfold keys update
  rw [List.getElem?_map, get_put _ _ _ _ bound, List.getElem?_map]
  split <;> rfl

variable [LinearOrder α] {a : Table α} {xs : List α} {i : ℕ} {x : α}

def Valid (xs : List α) (a : Table α) :=
  ∀ k b, (keys a)[k]? = some b →
    let ys := (chain a (k+1)).reverse
    ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = k+1 ∧ ∀ y ∈ ys, y ≤ b

theorem Valid.extend (v : Valid xs a) (order : (keys a).Pairwise (· < ·))
    (cut : First (lower x (keys a)) 0 (keys a).length i) :
    let ys := (chain a i).reverse
    ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = i ∧ ∀ y ∈ ys, y < x := by
  cases i with
  | zero => simp [chain]
  | succ k =>
    obtain ⟨b, entry, lt⟩ := lower_false.mp ((cut_iff order cut).mpr (Nat.lt_succ_self k))
    have ⟨sub, strict, len, bounded⟩ := v k b entry
    exact ⟨sub, strict, len, fun y hy => lt_of_le_of_lt (bounded y hy) lt⟩

theorem Valid.update (v : Valid xs a) (order : (keys a).Pairwise (· < ·))
    (cut : First (lower x (keys a)) 0 (keys a).length i) :
    Valid (xs ++ [x]) (update a x i) := by
  have bound : i ≤ a.length := by simpa [keys] using cut.2.1
  intro k b entry
  rw [keys_update _ _ _ bound, get_put _ _ _ _ (by simpa [keys] using bound)] at entry
  split at entry
  next h =>
    subst k
    obtain rfl := Option.some.inj entry
    have ⟨sub, strict, len, lt⟩ := v.extend order cut
    simp only [Increasing.update, chain.eq_2, get_put _ _ _ _ bound, ite_true, List.reverse_cons]
    refine ⟨sub.append_right _, List.pairwise_append.mpr ⟨strict, by simp, ?_⟩,
      by rw [List.length_append, len]; rfl, ?_⟩
    · intro y hy z hz
      rw [List.mem_singleton.mp hz]
      exact lt y hy
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (lt y h).le
      exact (List.mem_singleton.mp h).le
  next h =>
    have ⟨sub, strict, len, bounded⟩ := v k b entry
    have same : chain (Increasing.update a x i) (k+1) = chain a (k+1) := by
      simp only [Increasing.update, chain.eq_2, get_put _ _ _ _ bound, ite_eq_right h]
    rw [same]
    exact ⟨sub.trans (List.sublist_append_left _ _), strict, len, bounded⟩

def atLeast (x : α) (a : Table α) (i : ℕ) : Bool :=
  match a[i]? with
  | none => true
  | some (y, _) => decide (x ≤ y)

theorem atLeast_eq (x : α) (a : Table α) : atLeast x a = lower x (keys a) := by
  funext i
  unfold atLeast Subsequence.lower keys
  rw [List.getElem?_map]
  cases a[i]? <;> rfl

def push (a : Table α) (x : α) :=
  (binary (atLeast x a) 0 a.length).map (update a x)

def build (xs : List α) : Measured Probe (Table α) :=
  xs.foldl (fun t x => t.bind (push · x)) (.pure [])

theorem build_spec (xs : List α) :
    Valid xs (build xs).value ∧
    keys (build xs).value = (tails xs).value ∧ (build xs).cost = (tails xs).cost := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨by simp [Valid, build, Measured.pure, keys], rfl, rfl⟩
  | append_singleton xs x ih =>
    obtain ⟨v, eq, bill⟩ := ih
    have order := (tails_spec xs).2.1
    rw [← eq] at order
    have cut := (binary_spec (lower_mono order x) 0 (keys (build xs).value).length).2
    have add : build (xs ++ [x]) = (build xs).bind (push · x) := by
      simp [build, List.foldl_append]
    rw [add, tails_append]
    have len : (build xs).value.length = (keys (build xs).value).length := by simp [keys]
    simp only [Measured.bind, push, step, Measured.map, bill, ← eq, atLeast_eq, len]
    exact ⟨v.update order cut, keys_update _ _ _ (by simpa [keys] using cut.2.1), trivial⟩

def recover (xs : List α) :=
  (build xs).map fun a => (chain a a.length).reverse

theorem Valid.finish (v : Valid xs a) :
    let ys := (chain a a.length).reverse
    ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = a.length := by
  cases e : a.length with
  | zero => simp [chain]
  | succ k =>
    have h : k < (keys a).length := by simp [keys, e]
    have r := v _ _ (List.getElem?_eq_getElem h)
    exact ⟨r.1, r.2.1, r.2.2.1⟩

theorem recover_spec (xs : List α) :
    let z := recover xs
    z.value.Sublist xs ∧ z.value.Pairwise (· < ·) ∧
    (∀ ys : List α, ys.Sublist xs → ys.Pairwise (· < ·) → ys.length ≤ z.value.length) ∧
    z.value.length = (lis xs).value ∧ z.cost = (lis xs).cost := by
  obtain ⟨v, eq, bill⟩ := build_spec xs
  have ⟨sub, order, length⟩ := v.finish
  have len : (recover xs).value.length = (lis xs).value := by
    simp only [recover, lis, Measured.map, length, ← eq, keys, List.length_map]
  exact ⟨sub, order, fun ys h hy => ((lis_spec xs).2 ys h hy).trans_eq len.symm, len, bill⟩

theorem recover_bound (xs : List α) :
    (recover xs).cost ≤ xs.length * Nat.clog 2 ((recover xs).value.length + 1) := by
  obtain ⟨_, _, _, len, bill⟩ := recover_spec xs
  rw [len, bill]
  exact lis_output_bound xs

end AlgorithmAnalysis.Increasing
