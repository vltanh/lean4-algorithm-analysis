module
public import AlgorithmAnalysis.Sequences.Frequency

/-!
# Boyer–Moore majority vote

A live candidate has a positive balance. Each disagreement removes one
pair of different votes. The second pass tests the surviving candidate
against the original list. Each comparison tests equality of two keys.
-/

@[expose] public section
namespace AlgorithmAnalysis.Majority
open AlgorithmAnalysis.Ordering
variable {α : Type} [BEq α]

/-- `some (a,k)` represents `k+1` surviving votes for `a`. -/
abbrev State (α : Type) := Option (α × ℕ)

def step (s : State α) (x : α) : Measured Compare (State α) :=
  match s with
  | none => Measured.pure (some (x,0))
  | some (a,k) => Measured.tick Compare <|
      if x == a then some (a,k+1)
      else match k with
      | 0 => none
      | j+1 => some (a,j)

def vote (xs : List α) := Measured.fold step none xs

def balance : State α → ℕ
  | none => 0
  | some (_, k) => k+1

def support (a : α) : State α → ℕ
  | none => 0
  | some (b, k) => if b == a then k+1 else 0

theorem fold_cost (s : State α) (xs : List α) :
    (Measured.fold step s xs).cost ≤ xs.length := by
  induction xs generalizing s with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h : (step s x).cost ≤ 1 := by
      rcases s with _|⟨b,k⟩ <;> simp [step, Measured.pure]
    specialize ih (step s x).value
    simp only [Measured.fold, Measured.bind, List.length_cons]
    omega

theorem vote_cost (xs : List α) : (vote xs).cost ≤ xs.length - 1 := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    simpa [vote, Measured.fold, step, Measured.bind, Measured.pure] using
      fold_cost (some (x,0)) xs

/-- Return a key exactly when it receives strictly more than half the votes. -/
def solve (xs : List α) : Measured Compare (Option α) :=
  (vote xs).bind fun s =>
    match s with
    | none => Measured.pure none
    | some (a,_) => (Frequency.scan a xs).map fun n =>
        if xs.length < 2*n then some a else none

variable [LawfulBEq α]

private theorem cancel (a x : α) (s : State α) :
    2 * (support a s + (if x == a then 1 else 0)) + balance (step s x).value ≤
      balance s + 1 + 2 * support a (step s x).value := by
  rcases s with _|⟨b,k⟩
  · simp [step, Measured.pure, balance, support, Nat.add_comm]
  by_cases e : x = b
  · subst x
    simp [step, balance, support]
    split <;> omega
  by_cases f : b = a
  · subst b
    cases k <;> simp [step, balance, support, e]
    omega
  cases k <;> simp [step, balance, support, e, f] <;> split <;> omega

theorem fold_bound (a : α) (s : State α) (xs : List α) :
    let t := (Measured.fold step s xs).value
    2 * (xs.count a + support a s) + balance t ≤
      xs.length + balance s + 2 * support a t := by
  induction xs generalizing s with
  | nil =>
    simp [Measured.fold, Measured.pure, Nat.add_comm]
  | cons x xs ih =>
    specialize ih (step s x).value
    have h := cancel a x s
    simp only [Measured.fold, Measured.bind, List.count_cons, List.length_cons]
    dsimp only at ih
    omega

/-- Each canceled pair contains at most one vote for any given candidate. -/
theorem survivor (xs : List α) (a : α) (h : xs.length < 2 * xs.count a) :
    ∃ k, (vote xs).value = some (a,k) := by
  have e : 2 * xs.count a + balance (vote xs).value ≤
      xs.length + 2 * support a (vote xs).value := by
    simpa [vote, balance, support] using fold_bound a none xs
  rcases s : (vote xs).value with _|⟨b,k⟩
  · simp [s, support, balance] at e
    omega
  by_cases eq : b = a
  · exact ⟨k,by rw [eq]⟩
  simp [s, support, balance, eq] at e
  omega

theorem solve_iff (xs : List α) (a : α) :
    (solve xs).value = some a ↔ xs.length < 2 * xs.count a := by
  constructor
  · intro hit
    unfold solve at hit
    simp only [Measured.bind] at hit
    rcases h : (vote xs).value with _|⟨b,k⟩ <;> rw [h] at hit
    · contradiction
    simp only [Measured.map, (Frequency.scan_exact b xs).1] at hit
    split at hit
    · cases hit
      assumption
    contradiction
  · intro h
    obtain ⟨k,eq⟩ := survivor xs a h
    simp [solve, Measured.bind, eq, Measured.map, (Frequency.scan_exact a xs).1, h]

omit [LawfulBEq α] in
theorem solve_cost (xs : List α) :
    (solve xs).cost = (vote xs).cost + if (vote xs).value.isSome then xs.length else 0 := by
  unfold solve
  simp only [Measured.bind]
  rcases (vote xs).value with _|⟨a,k⟩
  · rfl
  · simp [Measured.map, (Frequency.scan_exact a xs).2]

theorem solve_spec (xs : List α) :
    (solve xs).cost ≤ 2 * xs.length - 1 ∧
    ∀ a, (solve xs).value = some a ↔ xs.length < 2 * xs.count a := by
  refine ⟨?_,solve_iff xs⟩
  rw [solve_cost]
  have := vote_cost xs
  split <;> omega

private theorem uniform (a : α) (n k : ℕ) :
    (Measured.fold step (some (a,k)) (List.replicate n a)).cost = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, Measured.fold, step, Measured.bind, ih, Nat.add_comm]

theorem sharp (a : α) (n : ℕ) :
    (solve (List.replicate n a)).cost = 2*n - 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨k,eq⟩ := survivor (List.replicate (n+1) a) a (by simp)
    rw [solve_cost, eq, List.length_replicate, List.replicate_succ]
    simp [vote, Measured.fold, step, Measured.bind, Measured.pure, uniform]
    omega

end AlgorithmAnalysis.Majority
