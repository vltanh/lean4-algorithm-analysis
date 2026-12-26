module
public import AlgorithmAnalysis.Core.Permute
public import AlgorithmAnalysis.Graphs.Traversal.Bucket

/-!
# Hamiltonian paths and circuits from a fixed start

Each trial appends an unused vertex reached by an outgoing arc. A circuit
returns its vertices without repeating the start. Its final test checks
the return arc, so a singleton circuit requires a loop.
-/

@[expose] public section
namespace AlgorithmAnalysis.Hamilton
open Bucket Permute
variable {n : ℕ} (a : Row n) (s : Fin n)

def trail (close : Bool) : Rule (Fin n) (Fin n) where
  extend x y := if y ∈ a x then some y else none
  accept x := !close || (a x).contains s

def solve (close : Bool) :=
  ((trail a s close).solve s ((List.finRange n).erase s)).map (Option.map (s::·))

def Visits (close : Bool) (l : List (Fin n)) :=
  l.Perm (List.finRange n) ∧ l.head? = some s ∧
    (l ++ if close then [s] else []).IsChain (fun x y => y ∈ a x)

theorem feasible_iff (close : Bool) (x : Fin n) (l : List (Fin n)) :
    (trail a s close).feasible x l = true ↔
      ((x :: l) ++ if close then [s] else []).IsChain (fun u v => v ∈ a u) := by
  induction l generalizing x with
  | nil => cases close <;> simp [Rule.feasible, trail, List.isChain_cons_cons]
  | cons y l ih =>
    rw [Rule.feasible]
    by_cases edge : y ∈ a x
    · simp [trail, edge, List.isChain_cons_cons] at ih ⊢
      exact ih y
    · simp [trail, edge, List.isChain_cons_cons]

theorem visits_iff (close : Bool) (l : List (Fin n)) :
    Visits a s close l ↔ ∃ xs, l = s :: xs ∧
      xs.Perm ((List.finRange n).erase s) ∧ (trail a s close).feasible s xs = true := by
  have perm := List.perm_cons_erase (List.mem_finRange s)
  constructor
  · rintro ⟨p, hd, path⟩
    obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hd
    exact ⟨xs, rfl, (List.perm_cons s).mp (p.trans perm),
      (feasible_iff a s close s xs).mpr path⟩
  · rintro ⟨xs, rfl, p, valid⟩
    exact ⟨(p.cons s).trans perm.symm, rfl, (feasible_iff a s close s xs).mp valid⟩

theorem solve_spec (close : Bool) :
    (solve a s close).Ensures (budget (n-1)) (fun out =>
      (∀ l, out = some l → Visits a s close l) ∧
      (out = none ↔ ¬∃ l, Visits a s close l)) := by
  have spec := (trail a s close).solve_spec s ((List.finRange n).erase s)
  rw [List.length_erase_of_mem (List.mem_finRange s), List.length_finRange] at spec
  refine ⟨spec.1, ?_, ?_⟩
  · intro l ok
    obtain ⟨xs, found, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (visits_iff a s close _).mpr ⟨xs, rfl, spec.2.1 xs found⟩
  · simp only [solve, Measured.map, Option.map_eq_none_iff, spec.2.2]
    apply not_congr
    constructor
    · rintro ⟨xs, p, yes⟩
      exact ⟨_, (visits_iff a s close _).mpr ⟨xs, rfl, p, yes⟩⟩
    · rintro ⟨l, path⟩
      obtain ⟨xs, _, p, yes⟩ := (visits_iff a s close l).mp path
      exact ⟨xs, p, yes⟩

/-- Every row contains all vertices except the start. Every extension
succeeds, and each candidate circuit fails on its return arc. -/
theorem sharp :
    solve (fun _ => (List.finRange n).erase s) s true = ⟨none, budget (n-1)⟩ := by
  let l := (List.finRange n).erase s
  let r := trail (fun _ => l) s true
  have miss : s ∉ l := (List.nodup_finRange n).not_mem_erase
  have exhaust := r.exhaustive s l
    (fun y hy _ => ⟨y, by simp [r, trail, hy]⟩)
    (fun _ => by simp [r, trail, miss])
  have len : l.length = n - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange s), List.length_finRange]
  change (r.solve s l).map (Option.map (s::·)) = _
  rw [exhaust, len]
  rfl

end AlgorithmAnalysis.Hamilton
