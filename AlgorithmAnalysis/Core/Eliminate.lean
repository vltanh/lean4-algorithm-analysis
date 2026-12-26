module
public import AlgorithmAnalysis.Core.Cost

/-!
# Early stopping and shrinking passes

A pass inspects candidates and either stops or returns a smaller state.
The size bound charges at most one test per candidate in a pass. Tests
may require work of their own.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured

variable {α σ u : Type}

/-- Return the first passing element and count the predicate calls made. -/
def first? (unit : Type) (p : α → Bool) : List α → Measured unit (Option α)
  | [] => .pure none
  | a :: l => (tick unit (p a)).bind fun ok =>
    if ok then .pure (some a) else first? unit p l

theorem first_spec (unit : Type) (p : α → Bool) (l : List α) :
    (first? unit p l).Ensures l.length (· = l.find? p) := by
  induction l with
  | nil => simp [first?, Ensures, pure]
  | cons a l ih =>
    obtain ⟨le, eq⟩ := ih
    by_cases h : p a
    · simp [Ensures, first?, bind, pure, h, List.find?]
    · simp [Ensures, first?, bind, h, eq, List.find?]
      omega

/-- A success at the last position inspects the entire list. -/
theorem first_last (unit : Type) {p : α → Bool} {l : List α} {x : α}
    (miss : ∀ y ∈ l, p y = false) (hit : p x = true) :
    first? unit p (l ++ [x]) = ⟨some x, l.length + 1⟩ := by
  induction l with
  | nil => simp [first?, bind, pure, hit]
  | cons a l ih =>
    have later := ih (fun y hy => miss y (List.mem_cons_of_mem a hy))
    simp [first?, bind, miss a List.mem_cons_self, later, Nat.add_comm]

/-- Stop when a pass returns `none` or all available rounds have been used. -/
def eliminate (step : σ → Measured u (Option σ)) : Nat → σ → Measured u σ
  | 0, s => .pure s
  | k+1, s => (step s).bind fun next =>
    match next with
    | none => .pure s
    | some t => eliminate step k t

def triangular (n : Nat) := n * (n + 1) / 2

theorem triangular_succ (n : Nat) : triangular (n+1) = n+1 + triangular n := by
  unfold triangular
  rw [Nat.add_mul, Nat.mul_add n (n+1) 1, Nat.mul_one, Nat.one_mul]
  omega

theorem triangular_mono {m n : Nat} (h : m ≤ n) : triangular m ≤ triangular n :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

/-- The budget is independent of the fuel. A successful pass strictly
reduces size and a terminal pass also pays for the tests it performs. -/
theorem eliminate_bound (step : σ → Measured u (Option σ)) (size : σ → Nat)
    (pass : ∀ s, (step s).Ensures (size s) fun r => ∀ t, r = some t → size t < size s)
    (k : Nat) (s : σ) : (eliminate step k s).cost ≤ triangular (size s) := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨cost, drop⟩ := pass s
    simp only [eliminate, bind]
    split
    next =>
      have le : size s ≤ triangular (size s) := by
        cases size s with
        | zero => exact Nat.zero_le _
        | succ n => rw [triangular_succ]; exact Nat.le_add_right _ _
      exact Nat.le_trans cost le
    next t h =>
      have lt := drop t h
      have recCost := Nat.le_trans (ih t) (triangular_mono (Nat.le_sub_one_of_lt lt))
      have eq : triangular (size s) = size s + triangular (size s - 1) := by
        cases e : size s with
        | zero => omega
        | succ n => exact triangular_succ n
      rw [eq]
      exact Nat.add_le_add cost recCost

end AlgorithmAnalysis.Measured
