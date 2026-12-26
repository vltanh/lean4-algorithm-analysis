module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Permutation search with early rejection

Each attempt to extend a partial permutation costs one test. Reaching a
leaf costs one final test. The count excludes list traversal, erasure and
the internal work of the predicates supplied by the caller.
-/

@[expose] public section
namespace AlgorithmAnalysis.Permute
variable {α σ β : Type}
inductive Test | extension | finish

def first (f : α → Measured Test (Option β)) : List α → Measured Test (Option β)
  | [] => .pure none
  | a::l => (f a).bind fun y => if y.isSome then .pure y else first f l

/-- The charge on success covers the failed prefix and the first hit. -/
theorem first_hit {f : α → Measured Test (Option β)} {l : List α} {x : β}
    (h : (first f l).value = some x) :
    ∃ pre a post, l = pre ++ a :: post ∧
      (∀ b ∈ pre, (f b).value = none) ∧ (f a).value = some x ∧
      (first f l).cost = (pre.map fun b => (f b).cost).sum + (f a).cost := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases out : (f a).value with
    | none =>
      simp [first, Measured.bind, out] at h
      obtain ⟨pre, b, post, eq, failed, hit, cost⟩ := ih h
      refine ⟨a :: pre, b, post, by rw [eq, List.cons_append], ?_, hit, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨out, failed⟩
      · simp [first, Measured.bind, out, cost, Nat.add_assoc]
    | some y =>
      refine ⟨[], a, l, rfl, by simp, ?_, ?_⟩
      · simpa [first, Measured.bind, Measured.pure, out] using h
      · simp [first, Measured.bind, Measured.pure, out]

theorem first_some {f : α → Measured Test (Option β)} {l : List α} {x : β}
    (h : (first f l).value = some x) : ∃ a ∈ l, (f a).value = some x := by
  obtain ⟨pre, a, post, rfl, _, hit, _⟩ := first_hit h
  exact ⟨a, List.mem_append_right _ List.mem_cons_self, hit⟩

theorem first_none (f : α → Measured Test (Option β)) (l : List α) :
    (first f l).value = none ↔ ∀ a ∈ l, (f a).value = none := by
  induction l with
  | nil => simp [first, Measured.pure]
  | cons a l ih =>
    cases out : (f a).value <;> simp [first, Measured.bind, Measured.pure, out, ih]

theorem first_bound (f : α → Measured Test (Option β)) (l : List α)
    (c : ℕ) (h : ∀ a ∈ l, (f a).cost ≤ c) : (first f l).cost ≤ l.length * c := by
  induction l with
  | nil => simp [first, Measured.pure]
  | cons a l ih =>
    have front := h a List.mem_cons_self
    have tail := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    cases out : (f a).value <;>
      simp [first, Measured.bind, Measured.pure, out, Nat.succ_mul] <;> omega

/-- On failure all attempted branches contribute to the charge. -/
theorem first_cost (f : α → Measured Test (Option β)) (l : List α)
    (none : (first f l).value = .none) :
    (first f l).cost = (l.map fun a => (f a).cost).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨front, tail⟩ := List.forall_mem_cons.mp ((first_none _ _).mp none)
    simp [first, Measured.bind, front, ih ((first_none _ _).mpr tail)]

theorem first_reject (f : α → Measured Test (Option β)) (l : List α)
    (c : ℕ) (h : ∀ a ∈ l, f a = ⟨none, c⟩) : first f l = ⟨none, l.length * c⟩ := by
  induction l with
  | nil => simp [first, Measured.pure]
  | cons a l ih =>
    have tail := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp [first, Measured.bind, h a List.mem_cons_self, tail, Nat.succ_mul, Nat.add_comm]

def budget : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * (1+budget n)

structure Rule (α σ : Type) where
  extend : σ → α → Option σ
  accept : σ → Bool

namespace Rule
variable (r : Rule α σ)

def feasible : σ → List α → Bool
  | s, [] => r.accept s
  | s, a::l => match r.extend s a with | none => false | some t => feasible t l

variable [DecidableEq α]

def run : ℕ → σ → List α → Measured Test (Option (List α))
  | 0, s, _ => ⟨if r.accept s then some [] else none,1⟩
  | k+1, s, l =>
    first (fun a => (Measured.mk (r.extend s a) 1).bind fun z =>
      match z with
      | none => .pure none
      | some t => (run k t (l.erase a)).map (Option.map (a::·))) l

def solve (s : σ) (l : List α) := r.run l.length s l

theorem run_spec (k : ℕ) (s : σ) (l : List α) (len : l.length = k) :
    (r.run k s l).Ensures (budget k) (fun out =>
      (∀ ys, out = some ys → ys.Perm l ∧ r.feasible s ys = true) ∧
      (out = none ↔ ¬∃ ys, List.Perm ys l ∧ r.feasible s ys = true)) := by
  induction k generalizing s l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    cases accepted : r.accept s <;>
      simp [run, Measured.Ensures, budget, accepted, List.perm_nil, feasible]
  | succ k ih =>
    let f (a : α) : Measured Test (Option (List α)) :=
      (Measured.mk (r.extend s a) 1).bind fun z =>
        match z with
        | none => .pure none
        | some t => (r.run k t (l.erase a)).map (Option.map (a::·))
    have child (a : α) (ha : a ∈ l) (t : σ) :=
      ih t (l.erase a) (by rw [List.length_erase_of_mem ha, len, Nat.add_sub_cancel])
    have cap : (first f l).cost ≤ budget (k+1) := by
      rw [budget, ← len]
      apply first_bound
      intro a ha
      cases ext : r.extend s a with
      | none => simp [f, Measured.bind, Measured.pure, ext]
      | some t =>
        simpa [f, Measured.bind, Measured.map, ext] using (child a ha t).1
    have good (ys : List α) (ok : (first f l).value = some ys) :
        ys.Perm l ∧ r.feasible s ys = true := by
      obtain ⟨a, ha, found⟩ := first_some ok
      cases ext : r.extend s a with
      | none => simp [f, Measured.bind, Measured.pure, ext] at found
      | some t =>
        simp only [f, Measured.bind, Measured.map, ext, Option.map_eq_some_iff] at found
        obtain ⟨xs, hx, rfl⟩ := found
        obtain ⟨p, valid⟩ := (child a ha t).2.1 xs hx
        exact ⟨(p.cons a).trans (List.perm_cons_erase ha).symm, by simp [feasible, ext, valid]⟩
    rw [run]
    refine ⟨cap, good, ?_⟩
    change (first f l).value = none ↔ _
    constructor
    · rintro stop ⟨ys, p, valid⟩
      cases ys with
      | nil =>
        have := p.length_eq
        simp [len] at this
      | cons a xs =>
        have ha := p.mem_iff.mp List.mem_cons_self
        have tail := (List.perm_cons a).mp (p.trans (List.perm_cons_erase ha))
        have miss := (first_none f l).mp stop a ha
        cases ext : r.extend s a with
        | none => simp [feasible, ext] at valid
        | some t =>
          simp [f, Measured.bind, Measured.map, ext] at miss
          exact (child a ha t).2.2.mp miss ⟨xs, tail, by simpa [feasible, ext] using valid⟩
    · intro impossible
      cases out : (first f l).value with
      | none => rfl
      | some ys => exact False.elim (impossible ⟨ys, good _ out⟩)

theorem solve_spec (s : σ) (l : List α) :
    (r.solve s l).Ensures (budget l.length) (fun out =>
      (∀ ys, out = some ys → ys.Perm l ∧ r.feasible s ys = true) ∧
      (out = none ↔ ¬∃ ys, List.Perm ys l ∧ r.feasible s ys = true)) := by
  exact r.run_spec l.length s l rfl

/-- Every extension is available, and every completed permutation fails.
The search therefore visits the entire permutation tree. -/
theorem exhaustive (s : σ) (l : List α)
    (extend : ∀ a ∈ l, ∀ x, ∃ y, r.extend x a = some y)
    (reject : ∀ x, r.accept x = false) :
    r.solve s l = ⟨none, budget l.length⟩ := by
  suffices ∀ k, l.length = k → r.run k s l = ⟨none, budget k⟩ from this _ rfl
  intro k
  induction k generalizing l s with
  | zero =>
    intro _
    simp [run, reject, budget]
  | succ k ih =>
    intro len
    rw [run, budget, ← len]
    apply first_reject
    intro a ha
    obtain ⟨y, yes⟩ := extend a ha s
    have child := ih y (l.erase a) (fun b hb => extend b (List.mem_of_mem_erase hb))
      (by rw [List.length_erase_of_mem ha, len, Nat.add_sub_cancel])
    simp [Measured.bind, yes, child, Measured.map]

theorem sharp (l : List α) :
    let reject : Rule α Unit := ⟨fun _ _ => some (),fun _ => false⟩
    (reject.solve () l).cost = budget l.length := by
  let reject : Rule α Unit := ⟨fun _ _ => some (), fun _ => false⟩
  exact congrArg Measured.cost
    (reject.exhaustive () l (fun _ _ _ => ⟨(), rfl⟩) (fun _ => rfl))

end Rule

theorem factorial_lower (n : ℕ) : n.factorial ≤ budget n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.factorial_succ, budget]
    exact Nat.mul_le_mul_left _ (Nat.le_trans ih (Nat.le_add_left _ _))

theorem budget_slack (n : ℕ) : budget n + 2 ≤ 4 * n.factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have h := Nat.mul_le_mul_left (n+1+1) ih
      rw [Nat.mul_add] at h
      rw [budget, Nat.factorial_succ, Nat.mul_left_comm 4, Nat.mul_add, Nat.mul_one]
      omega

theorem factorial_bound (n : ℕ) : budget n ≤ 4 * n.factorial := by
  exact Nat.le_trans (Nat.le_add_right _ 2) (budget_slack n)

end AlgorithmAnalysis.Permute
