module
public import AlgorithmAnalysis.Core.Eliminate
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.Graphs.Traversal.Kahn
public import AlgorithmAnalysis.Graphs.Traversal.Peeling

/-!
# Cost of repeated source and degree tests

The units are calls of the source predicate and tests of the degree
condition. A call can inspect multiple vertices and adjacency entries.
-/

@[expose] public section
namespace AlgorithmAnalysis.Search
open Bucket Measured Finset
variable {n : ℕ}

namespace Kahn

inductive Test | source
abbrev State (n : ℕ) := List (Fin n) × List (Fin n)

/-- Pending vertices and the reversed output are the state of a pass. -/
def step (a : Row n) (s : State n) : Measured Test (Option (State n)) :=
  (first? Test (source a s.1) s.1).map fun r =>
    r.map fun v => (s.1.erase v, v :: s.2)

theorem step_bound (a : Row n) (s : State n) :
    (step a s).Ensures s.1.length fun r => ∀ t, r = some t → t.1.length < s.1.length := by
  obtain ⟨cost, value⟩ := first_spec Test (source a s.1) s.1
  refine ⟨cost, ?_⟩
  simp only [step, Measured.map, value]
  cases h : s.1.find? (source a s.1) with
  | none => simp
  | some v =>
    have mem := List.mem_of_find?_eq_some h
    simp [List.length_erase_of_mem mem, Nat.sub_lt (List.length_pos_of_mem mem) Nat.zero_lt_one]

theorem simulate (a : Row n) (k : ℕ) (p r : List (Fin n)) :
    (eliminate (step a) k (p,r)).value =
      ((peel a k p).2, (peel a k p).1.reverse ++ r) := by
  induction k generalizing p r with
  | zero => simp [eliminate, Measured.pure, peel]
  | succ k ih =>
    simp only [eliminate, Measured.bind, step, Measured.map,
      (first_spec Test (source a p) p).2, peel]
    cases h : p.find? (source a p) with
    | none => simp [Measured.pure]
    | some v =>
      change (eliminate (step a) k (p.erase v,v::r)).value = _
      rw [ih]
      simp

def measured (a : Row n) :=
  (eliminate (step a) n (List.finRange n, [])).map fun s => (s.2.reverse, s.1)

theorem measured_spec (a : Row n) :
    (measured a).Ensures (n * (n+1) / 2) (· = kahn a) := by
  constructor
  · have b := eliminate_bound (step a) (fun s => s.1.length) (step_bound a) n
      (List.finRange n, [])
    simpa [measured, Measured.map, triangular] using b
  · simp [measured, Measured.map, simulate, kahn]

/-- Arcs from every larger index to each smaller one force every search
to succeed at its last candidate. -/
def descending (n : ℕ) : Row n := fun x => (List.finRange n).filter (· < x)

private theorem descending_cost (p r : List (Fin n)) (ord : p.Pairwise (· < ·)) :
    (eliminate (step (descending n)) p.length (p,r)).cost = triangular p.length := by
  induction p using List.reverseRecOn generalizing r with
  | nil => simp [eliminate, Measured.pure, triangular]
  | append_singleton l x ih =>
    obtain ⟨sorted, _, all⟩ := List.pairwise_append.mp ord
    have lt : ∀ y ∈ l, y < x := fun y hy => all y hy x List.mem_cons_self
    have miss : ∀ y ∈ l, source (descending n) (l ++ [x]) y = false := by
      intro y hy
      simp only [source, Bool.not_eq_false', List.any_eq_true]
      exact ⟨x, by simp, by simp [descending, lt y hy]⟩
    have hit : source (descending n) (l ++ [x]) x = true := by
      simp [source, descending]
      intro y hy
      exact (lt y hy).le
    have absent : x ∉ l := fun h => (lt x h).false
    have last := first_last Test miss hit
    have pass : step (descending n) (l ++ [x],r) = ⟨some (l,x::r),l.length+1⟩ := by
      simp [step, Measured.map, last, List.erase_append_right _ absent]
    simp only [List.length_append, List.length_singleton, eliminate, pass, Measured.bind]
    exact congrArg (l.length+1 + ·) (ih (x::r) sorted) |>.trans (triangular_succ l.length).symm

theorem measured_sharp (n : ℕ) :
    (measured (descending n)).cost = n * (n+1) / 2 := by
  have h := descending_cost (List.finRange n) [] (List.pairwise_lt_finRange n)
  simpa [measured, Measured.map, triangular] using h
end Kahn

namespace Core

inductive Test | degree

/-- Every pending vertex undergoes a degree test, even in the final stable pass. -/
def round (a : Row n) (k : ℕ) (s : Finset (Fin n)) : Measured Test (Option (Finset (Fin n))) :=
  let t := prune a k s
  ⟨if t = s then none else some t, s.card⟩

theorem round_spec (a : Row n) (k : ℕ) (s : Finset (Fin n)) :
    (round a k s).Ensures s.card fun r => ∀ t, r = some t → t.card < s.card := by
  refine ⟨le_rfl, ?_⟩
  simp only [round]
  split
  · simp
  next ne =>
    rintro _ eq
    cases eq
    exact lt_of_not_ge fun le => ne (eq_of_subset_of_card_le (filter_subset _ _) le)

theorem simulate (a : Row n) (k i : ℕ) (s : Finset (Fin n)) :
    (eliminate (round a k) i s).value = peel a k i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [eliminate, peel]
    by_cases h : prune a k s = s
    · simp [round, h, Measured.bind, Measured.pure]
    · simp only [Measured.bind, round, ite_eq_right h]
      exact ih _

def measured (a : Row n) (k : ℕ) := eliminate (round a k) n univ

theorem measured_spec (a : Row n) (k : ℕ) :
    (measured a k).Ensures (triangular n) (· = kCore a k) := by
  refine ⟨?_, simulate a k n univ⟩
  simpa [measured] using eliminate_bound _ Finset.card (round_spec a k) n univ

/-- Share the layers across all core number lookups. -/
def numbers (a : Row n) :=
  (tabulate fun i : Fin (n+1) => measured a i.val).map fun layers =>
    fun v => univ.sup fun i => if v ∈ layers i then i.val else 0

theorem numbers_spec (a : Row n) :
    (numbers a).Ensures ((n+1) * triangular n) (· = coreNumber a) := by
  obtain ⟨cost, val⟩ := tabulate_uniform (fun i : Fin (n+1) => measured a i.val)
    (fun i => kCore a i.val) (triangular n) (fun i => measured_spec a i.val)
  refine ⟨cost, ?_⟩
  simp only [numbers, Measured.map, val, coreNumber]
  funext v
  simp

theorem degeneracy_spec (a : Row n) :
    ((numbers a).map (fun f => univ.sup f)).Ensures ((n+1) * triangular n)
      (· = degeneracy a) :=
  (numbers_spec a).map _ fun _ h => h ▸ rfl

end Core
end AlgorithmAnalysis.Search
