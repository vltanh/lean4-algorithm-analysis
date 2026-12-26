module
public import AlgorithmAnalysis.Graphs.Paths.BellmanFord

/-!
# The potential in Johnson's algorithm

An all-zero scan computes the pointwise minimum of the single-source scans.
In the absence of a negative closed walk, its labels are minimum costs from
arbitrary starting vertices. The feasibility check detects a negative closed
walk in any component.
-/

@[expose] public section

namespace AlgorithmAnalysis.Closure

open Scan Cost
variable {n : ℕ} {g : Input n} {s x y : Fin n} {w : ℤ}

namespace Scan

/-- A pointwise minimum over the source coordinate. -/
def Least (a : Cost) (f : Fin n → Cost) : Prop :=
  (∃ i, f i = a) ∧ ∀ i z, le (f i) z → le a z

variable {a b : Cost} {u v : Fin n → Cost}

theorem Least.shift (h : Least a u) (w : ℤ) :
    Least (add a (val w)) (fun i => add (u i) (val w)) := by
  obtain ⟨i, hi⟩ := h.1
  refine ⟨⟨i, by simp [hi]⟩, ?_⟩
  intro j z e
  obtain ⟨p, q, hp, hq, bound⟩ := (add_iff ..).mp e
  exact (add_iff ..).mpr ⟨p, q, h.2 j _ hp, hq, bound⟩

theorem Least.combine (h : Least a u) (k : Least b v) :
    Least (better a b) (fun i => better (u i) (v i)) := by
  have low (i z) : le (better (u i) (v i)) z → le (better a b) z := by
    rw [better_iff, better_iff]
    exact Or.imp (h.2 i z) (k.2 i z)
  refine ⟨?_, low⟩
  have choice : better a b = a ∨ better a b = b := by
    cases a <;> cases b <;> simp [better, min_def]
    omega
  rcases choice with ha | hb
  · obtain ⟨i, hi⟩ := h.1
    refine ⟨i, Cost.eq_of_tests fun z => ⟨low i z, ?_⟩⟩
    rw [ha, better_iff, hi]
    exact Or.inl
  · obtain ⟨i, hi⟩ := k.1
    refine ⟨i, Cost.eq_of_tests fun z => ⟨low i z, ?_⟩⟩
    rw [hb, better_iff, hi]
    exact Or.inr

def Envelope (d : Row n) (D : Fin n → Row n) := ∀ y : Fin n, Least d[y] (fun s => (D s)[y])

variable {d : Row n} {D : Fin n → Row n}

theorem Envelope.single (h : Envelope d D) (g : Input n) (x y : Fin n) :
    Envelope (update g x d y) (fun s => update g x (D s) y) := by
  intro i
  by_cases e : y = i
  · subst i
    simpa [update] using (h y).combine ((h x).shift ((g x y).getD 0))
  · simpa [update, Vector.getElem_set, Fin.ext_iff.mpr.mt e] using h i

theorem Envelope.fold {α : Type} (f : Row n → α → Row n)
    (step : ∀ {d : Row n} {D : Fin n → Row n}, Envelope d D → ∀ a, Envelope (f d a) (fun s => f (D s) a))
    (h : Envelope d D) (l : List α) :
    Envelope (l.foldl f d) (fun s => l.foldl f (D s)) := by
  induction l generalizing d D with
  | nil => exact h
  | cons a _ ih => exact ih (step h a)

theorem Envelope.relax_row (h : Envelope d D) (g : Input n) (x : Fin n) :
    Envelope (relax g (arcs g) d x) (fun s => relax g (arcs g) (D s) x) := by
  simp only [relax_eq]
  exact Envelope.fold _ (fun h y => h.single g x y) h _

theorem all_sources (g : Input n) :
    Envelope (rounds g (fun _ => val 0)) (fun s => stage g s (n-1)) := by
  have zero : Envelope (Vector.ofFn (fun _ => val 0)) (fun s : Fin n => initial s) := by
    intro y
    refine ⟨⟨y, by simp [initial, seed]⟩, ?_⟩
    intro i z e
    by_cases hy : y = i <;> simp [initial, seed, hy, le] at e ⊢
    exact e
  have full {d : Row n} {D : Fin n → Row n} (h : Envelope d D) :
      Envelope (scan g d (List.finRange n)) (fun s => scan g (D s) (List.finRange n)) :=
    Envelope.fold _ (fun h x => h.relax_row g x) h _
  simp only [← rounds_eq]
  simp [rounds, Std.Legacy.Range.size]
  exact Envelope.fold (fun r (_ : ℕ) => scan g r (List.finRange n))
    (fun h _ => full h) zero _

end Scan

/-- The all-zero initialization makes every vertex a possible starting point. -/
theorem potential_spec (g : Input n) (y : Fin n) :
    (∃ s, Walk g s y (potential g y)) ∧
    ∀ s z, le (stage g s (n-1))[y] z → potential g y ≤ z := by
  have e := all_sources g y
  obtain ⟨s, hs⟩ := e.1
  dsimp only at hs
  have upper := e.2 y 0 (retain (Nat.zero_le _) y 0 (by simp [stage, initial, seed, le]))
  rcases stage_sound g s (n-1) y with hi | ⟨w, hv, u⟩
  · rw [← hs, hi] at upper; contradiction
  have eq := hs.symm.trans hv
  have atY : potential g y = w := by
    simp only [potential, cache_at]
    rw [eq]
  rw [atY]
  refine ⟨⟨s, u⟩, ?_⟩
  intro t z bound
  have b := e.2 t z bound
  rw [eq] at b
  exact b

/-- With nonnegative closed walks, Johnson's labels give the minimum cost
over all possible origins, including the empty walk at the destination. -/
theorem potential_minimum (safe : ∀ p c, Walk g p p c → 0 ≤ c) (y : Fin n) :
    (∃ s, Walk g s y (potential g y)) ∧ ∀ s w, Walk g s y w → potential g y ≤ w := by
  refine ⟨(potential_spec g y).1, ?_⟩
  intro s w u
  rcases bound_or_cycle u with bound | ⟨p, _, _, c, _, loop, neg, _⟩
  · exact (potential_spec g y).2 s w bound
  · exact (neg.not_ge (safe p c loop)).elim

theorem feasible_iff (g : Input n) (h : Fin n → ℤ) :
    feasible g h ↔ ∀ x y w, g x y = some w → h y ≤ h x + w := by
  simp only [feasible, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  constructor
  · intro ok x y w e
    simpa [e] using ok x y (edge_iff.mpr ⟨w, e⟩)
  · intro ok x y hy
    obtain ⟨w, e⟩ := edge_iff.mp hy
    simpa [e] using ok x y w e

theorem feasible_walk {h : Fin n → ℤ} (ok : feasible g h) (u : Walk g x y w) :
    h y ≤ h x + w := by
  induction u with
  | nil => simp
  | arc e => exact (feasible_iff g h).mp ok _ _ _ e
  | join _ _ a b => omega

/-- The actual potential test succeeds exactly in the absence of a negative
closed walk, including components unreachable from a given source. -/
theorem potential_feasible_iff (g : Input n) :
    feasible g (potential g) ↔ ∀ p c, Walk g p p c → 0 ≤ c := by
  constructor
  · intro ok p c loop
    have := feasible_walk ok loop
    omega
  · intro safe
    apply (feasible_iff ..).mpr
    intro x y w e
    obtain ⟨s, u⟩ := (potential_minimum safe x).1
    exact (potential_minimum safe y).2 s _ (u.join (.arc e))

theorem exists_feasible_iff (g : Input n) :
    (∃ h, feasible g h) ↔ ∀ p c, Walk g p p c → 0 ≤ c := by
  refine ⟨?_, fun safe => ⟨potential g, (potential_feasible_iff g).mpr safe⟩⟩
  rintro ⟨h, ok⟩ p c loop
  have := feasible_walk ok loop
  omega

end AlgorithmAnalysis.Closure
