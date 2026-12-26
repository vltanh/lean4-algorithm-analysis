module
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Graphs.Rules.Relaxation
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Graphs.Paths.Heuristic
public import Mathlib.Tactic.DeriveFintype

/-!
# Johnson's algorithm with separate event counts

An all-zero Bellman-Ford scan computes a candidate potential. The
feasibility pass visits every arc, even after a failed inequality.
For a feasible potential, each source runs a complete label-setting
search with linear minimum selection. The search counter charges key
comparisons and arc relaxations.
-/

@[expose] public section
namespace AlgorithmAnalysis.AllPairs
open Closure Setting Bounds
variable {n : ℕ}

inductive Phase | scan | check | search
  deriving DecidableEq, Fintype

def prepare (g : Input n) :=
  (Measured.fold (fun d (_ : ℕ) => pass g d (List.finRange n))
    (Vector.ofFn (fun _ => Cost.val 0)) (List.range (n - 1))).map fun d =>
      cache fun i => match d[i]'i.isLt with | .val w => w | _ => 0

def check (g : Input n) (p : Fin n → ℤ) :=
  Measured.fold (fun ok x => Measured.count Phase
    (fun yes y => yes && decide (p y ≤ p x + (g x y).getD 0)) ok (arcs g x))
      true (List.finRange n)

def rows (g : Input n) (p : Fin n → ℤ) :=
  Measured.tabulate fun s =>
    (search (heuristic g s (fun x => -p x)) (fun _ => false)).map fun d =>
      cache fun t => tagged ((d t).map (· - (-p t)))

def johnson (g : Input n) : Joint Phase (Option (Matrix n)) :=
  (Joint.atEvent Phase.scan (prepare g)).bind fun p =>
    (Joint.atEvent Phase.check (check g p)).bind fun ok =>
      if ok then (Joint.atEvent Phase.search (rows g p)).map some
      else Joint.pure none

theorem prepare_exact (g : Input n) :
    prepare g = ⟨potential g, (n - 1) * arcCount g⟩ := by
  unfold prepare
  rw [Measured.fold_exact _ (fun d (_ : ℕ) => Scan.scan g d (List.finRange n))
    (fun _ => arcCount g) (fun d _ => pass_exact g d _)]
  simp only [Measured.map, Measured.mk.injEq]
  constructor
  · have full : (List.range (n - 1)).foldl (fun d _ => Scan.scan g d (List.finRange n))
        (Vector.ofFn (fun _ => Cost.val 0)) = rounds g (fun _ => Cost.val 0) := by
      simp [Scan.scan, rounds, Std.Legacy.Range.size, List.range_eq_range']
    rw [full]
    funext x
    simp only [potential, cache_at]
    cases (rounds g (fun _ => Cost.val 0))[x] <;> rfl
  · rw [List.map_const', List.sum_replicate_nat, List.length_range]

theorem fold_all {α : Type} (f : α → Bool) (a : Bool) (l : List α) :
    l.foldl (fun ok x => ok && f x) a = (a && l.all f) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]

theorem check_exact (g : Input n) (p : Fin n → ℤ) :
    check g p = ⟨feasible g p, arcCount g⟩ := by
  let valid (x y : Fin n) := decide (p y ≤ p x + (g x y).getD 0)
  let row x := (arcs g x).all (valid x)
  have step (ok : Bool) (x : Fin n) :
      Measured.count Phase (fun yes y => yes && valid x y) ok (arcs g x) =
        ⟨ok && row x, (arcs g x).length⟩ := by
    rw [Measured.count_exact, fold_all]
  rw [check, Measured.fold_exact _ (fun ok x => ok && row x) _ step, fold_all, Bool.true_and]
  rfl

/-- Negating the potential gives a consistent heuristic. Reading an
endpoint from a complete run agrees with stopping at that endpoint. -/
theorem source_exact (g : Input n) (p : Fin n → ℤ) (ok : feasible g p) (s : Fin n) :
    (search (heuristic g s (fun x => -p x)) (fun _ => false)).map
      (fun d => cache fun t => tagged ((d t).map (· - (-p t)))) =
      ⟨floyd g s, n * (n - 1) / 2 + arcCount g⟩ := by
  have consistent := (consistent_iff_feasible g p).mpr ok
  have safe := heuristic_safe s consistent
  rw [Measured.map, Measured.mk.injEq]
  refine ⟨?_, (all_spec _ safe).1⟩
  funext t
  rw [cache_at, ← goal_eq_all _ safe t]
  exact astar_eq_floyd _ _ _ _ consistent

theorem rows_exact (g : Input n) (p : Fin n → ℤ) (ok : feasible g p) :
    rows g p = ⟨floyd g, n * (n * (n - 1) / 2 + arcCount g)⟩ := by
  change Measured.mk (rows g p).value (rows g p).cost = _
  rw [Measured.mk.injEq]
  simp only [rows, Measured.tabulate_value, Measured.tabulate_cost, source_exact g p ok]
  simp

/-- The feasibility branch determines both the result and the charge
for all the source searches. -/
theorem johnson_exact (g : Input n) :
    johnson g =
      ⟨if feasible g (potential g) then some (floyd g) else none,
        Pi.single Phase.scan ((n - 1) * arcCount g) +
          (Pi.single Phase.check (arcCount g) +
            Pi.single Phase.search (if feasible g (potential g) then
              n * (n * (n - 1) / 2 + arcCount g) else 0))⟩ := by
  simp only [johnson, prepare_exact, Joint.atEvent, Joint.bind, check_exact]
  by_cases ok : feasible g (potential g)
  · simp [ok, rows_exact _ _ ok, Joint.map]
  simp [ok, Joint.pure]

theorem johnson_spec (g : Input n) :
    let z := johnson g
    z.cost .scan = (n - 1) * arcCount g ∧ z.cost .check = arcCount g ∧
    (z.value = none ↔ ∃ x c, Walk g x x c ∧ c < 0) ∧
    (z.value = none → z.cost .search = 0) ∧
    (∀ r, z.value = some r → r = floyd g ∧ z.cost .search = n * (n * (n - 1) / 2 + arcCount g)) := by
  have failure : ¬feasible g (potential g) ↔ ∃ x c, Walk g x x c ∧ c < 0 := by
    rw [potential_feasible_iff]
    push Not
    rfl
  rw [johnson_exact, ← failure]
  by_cases ok : feasible g (potential g) <;> simp [ok]

theorem johnson_none_iff (g : Input n) :
    (johnson g).value = none ↔ ∃ i, floyd g i i = Cost.neg := by
  rw [(johnson_spec g).2.2.1]
  constructor
  · rintro ⟨x, c, loop, neg⟩
    exact ⟨x, (floyd_neg_iff _ _ _).mpr ⟨x, 0, 0, c, .nil _, loop, neg, .nil _⟩⟩
  rintro ⟨i, h⟩
  obtain ⟨x, _, _, c, _, loop, neg, _⟩ := (floyd_neg_iff _ _ _).mp h
  exact ⟨x, c, loop, neg⟩

theorem johnson_some_iff (g : Input n) (r : Matrix n) :
    (johnson g).value = some r ↔ (∀ x c, Walk g x x c → 0 ≤ c) ∧ r = floyd g := by
  rw [johnson_exact, ← potential_feasible_iff]
  by_cases ok : feasible g (potential g) <;> simp [ok, eq_comm]

/-- Price the phases independently in a common unit. A failed feasibility
pass pays for the scans and checks alone. -/
theorem johnson_charge (unit : Type) (w : Phase → ℕ) (g : Input n) :
    (johnson g).charge unit (Profile.price w) =
      ⟨if feasible g (potential g) then some (floyd g) else none,
        w .scan * ((n - 1) * arcCount g) + w .check * arcCount g +
          (if feasible g (potential g) then
            w .search * (n * (n * (n - 1) / 2 + arcCount g)) else 0)⟩ := by
  have priced (p : Fin n → ℤ) :
      ((Joint.atEvent Phase.search (rows g p)).map some).charge unit (Profile.price w) =
        ((rows g p).reprice unit (w .search)).map some :=
    congrArg (Measured.map some) (Joint.charge_atEvent unit w .search (rows g p))
  simp only [johnson, Joint.charge_bind, Joint.charge_atEvent, prepare_exact, check_exact,
    Measured.bind, Measured.reprice]
  by_cases ok : feasible g (potential g)
  · simp only [ok, ↓reduceIte, priced]
    simp only [rows_exact g _ ok, Measured.reprice, Measured.map,
      Nat.add_assoc]
  simp [ok, Joint.pure, Joint.charge, Profile.price]

end AlgorithmAnalysis.AllPairs
