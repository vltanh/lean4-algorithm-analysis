module
public import AlgorithmAnalysis.Graphs.PriorityScan.Program
public import AlgorithmAnalysis.RAM.Charges

/-!
# Verifying a client of the heap scan

Prove a predicate on the pending vertices, keys and parents at initialization
and after each maximum extraction. The scan provides termination, the heap
accounting, and the order in which the outgoing arcs are processed.
-/

@[expose] public section

namespace AlgorithmAnalysis.Bounds
open AlgorithmAnalysis.RAM Engine Finset

abbrev Assertion := Finset ℕ → Keys → Parents → Prop

/-- The step sees only the abstract changes to keys and parents. -/
structure Invariant (G : Network) (rule : Rule) (I : Assertion) : Prop where
  init : ∀ r p, (∀ y < G.n, r y = G.seed y) → I (range G.n) r p
  step : ∀ {X r p x s q}, I X r p → x ∈ X → (∀ y ∈ X, r y ≤ r x) →
    Batch rule G x (X.erase x) (G.adj x) r p s q → I (X.erase x) s q

variable {G : Network} {rule : Rule} {I : Assertion} {m : Memory}

theorem Invariant.of_trace (h : Invariant G rule I) {X r p a b}
    (trace : Trace rule G X r p a b) : I X r p := by
  induction trace with
  | start seed => exact h.init _ _ seed
  | step _ member best batch ih => exact h.step ih member best batch

/-- The same program meets the postcondition and the concrete instruction budget. -/
theorem Invariant.run (h : Invariant G rule I) (input : Input G m) :
    Within (greedy rule) m (time G.n G.m) fun t =>
      I ∅ (t.realArray "r") (t.natArray "par") :=
  (greedy_spec rule input).mono le_rfl (fun _ => h.of_trace)

/-- Charge for expression evaluation as well as assignments and guards. -/
theorem Invariant.fine (h : Invariant G rule I) (input : Input G m) :
    ∃ k t, Charges.Bill Charges.fee (greedy rule) m k t ∧
      k ≤ Charges.peak Charges.fee (greedy rule) * time G.n G.m ∧
      I ∅ (t.realArray "r") (t.natArray "par") :=
  Charges.within (h.run input) le_rfl

/-- Compose clients with different intermediate specifications and add their budgets. -/
theorem sequence {P Q : Program} {R S : Memory → Prop} {b c : ℕ}
    (first : Within P m b R) (next : ∀ t, R t → Within Q t c S) :
    Within (.seq P Q) m (b + c) S := by
  obtain ⟨i, t, a, hi, r⟩ := first
  obtain ⟨j, u, d, hj, s⟩ := next t r
  exact ⟨_, u, .seq a d, Nat.add_le_add hi hj, s⟩

end AlgorithmAnalysis.Bounds
