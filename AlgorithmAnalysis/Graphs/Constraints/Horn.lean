module
public import AlgorithmAnalysis.Graphs.Constraints.Forward
public import Mathlib.Data.Finset.Option

/-!
# Horn satisfiability by forward chaining

An empty premise asserts a fact. An absent conclusion forbids the
simultaneous truth of the premises. Propagation marks the absent
conclusion just when no satisfying set exists.
-/

@[expose] public section
namespace AlgorithmAnalysis.Horn
open Forward
variable {α : Type}

/-- A conjunction of variables implies a variable or false. -/
structure Clause (α : Type) where
  body : List α
  head : Option α
  deriving Repr

def Holds (cs : List (Clause α)) (t : Set α) :=
  ∀ c ∈ cs, (∀ a ∈ c.body, a ∈ t) → ∃ x, c.head = some x ∧ x ∈ t

def program (cs : List (Clause α)) : Rules (Option α) cs.length :=
  ⟨fun i => (cs.get i).body.map some, fun i => (cs.get i).head⟩

def size (cs : List (Clause α)) := cs.length + (cs.map fun c => c.body.length).sum

theorem size_eq (cs : List (Clause α)) :
    size cs = cs.length + volume (program cs) := by
  have e := List.map_ofFn (f := cs.get) (g := fun c => c.body.length)
  rw [List.ofFn_get] at e
  simp [size, volume, program, e,List.sum_ofFn]

def lift (t : Set α) : Set (Option α) := {y | ∃ x, y = some x ∧ x ∈ t}

theorem closed_iff (cs : List (Clause α)) (t : Set α) :
    Closed (program cs) (lift t) ↔ Holds cs t := by
  constructor
  · intro closed c mem facts
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    apply closed i
    intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,rfl,facts x hx⟩
  · intro ok i h
    apply ok _ (List.get_mem cs i)
    intro x hx
    obtain ⟨y,e,m⟩ := h (some x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact (Option.some.inj e).symm ▸ m

theorem lift_erase {s : Finset (Option α)} (h : none ∉ s) : lift (s.eraseNone : Set α) = (s : Set (Option α)) := by
  ext o
  cases o <;> simp [lift,h]

variable [DecidableEq α]

def solve (cs : List (Clause α)) : Measured Event (Option (Finset α)) :=
  (closure (program cs)).map fun s => if none ∈ s then none else some s.eraseNone

theorem solve_cost (cs : List (Clause α)) : (solve cs).cost ≤ 2 * size cs := by
  rw [size_eq]
  exact (closure_spec (program cs)).1

theorem least {cs : List (Clause α)} {s : Finset α} (found : (solve cs).value = some s) :
    Holds cs ↑s ∧ ∀ t : Set α, Holds cs t → ↑s ⊆ t := by
  obtain ⟨_,closed,small⟩ := closure_spec (program cs)
  simp only [solve,Measured.map] at found
  split at found
  · contradiction
  next h =>
    cases found
    apply And.intro
    · rw [← closed_iff,lift_erase h]
      exact closed
    intro t valid x hx
    obtain ⟨y,e,m⟩ := small (lift t) ((closed_iff cs t).mpr valid)
      (Finset.mem_eraseNone.mp hx)
    exact (Option.some.inj e).symm ▸ m

theorem unsat (cs : List (Clause α)) : (solve cs).value = none ↔ ¬ ∃ t, Holds cs t := by
  constructor
  · rintro h ⟨t,valid⟩
    have sub := (closure_spec (program cs)).2.2 (lift t) ((closed_iff cs t).mpr valid)
    simp only [solve,Measured.map] at h
    split at h
    · next bad =>
      obtain ⟨x,eq,_⟩ := sub bad
      contradiction
    contradiction
  intro h
  cases e : (solve cs).value with
  | none => rfl
  | some s => exact absurd ⟨↑s,(least e).1⟩ h

end AlgorithmAnalysis.Horn
