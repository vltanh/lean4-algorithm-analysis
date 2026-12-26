module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Visit each adjacency list at most once

A client chooses the vertex type, the data stored in each row and the update
performed on each entry. The schedule can omit or repeat vertices. Each
request costs one event, plus one event per entry scanned on a first visit.
-/

@[expose] public section
namespace AlgorithmAnalysis.Bounds
open Finset

inductive ScanEvent | request | entry

namespace Expansion
variable {V E σ : Type} [DecidableEq V]
variable (rows : V → List E) (update : σ → V → E → σ)

def remaining (pending : Finset V) := ∑ v ∈ pending, (rows v).length

def visit (state : Finset V × σ) (v : V) :=
  if v ∈ state.1 then
    (state.1.erase v, (rows v).foldl (fun s e => update s v e) state.2)
  else state

def step (state : Finset V × σ) (v : V) : Measured ScanEvent (Finset V × σ) :=
  if v ∈ state.1 then
    (Measured.mk () 1).bind fun _ =>
      (Measured.count ScanEvent (fun s e => update s v e) state.2 (rows v)).map
        fun s => (state.1.erase v, s)
  else ⟨state, 1⟩

def run (pending : Finset V) (s : σ) (schedule : List V) :=
  Measured.fold (step rows update) (pending, s) schedule

/-- The local invariant obligation is only for an unvisited vertex.
The potential left on omitted vertices is available to a subsequent scan. -/
theorem run_spec (I : Finset V → σ → Prop)
    (advance : ∀ p s v, I p s → v ∈ p →
      I (p.erase v) ((rows v).foldl (fun t e => update t v e) s))
    (p : Finset V) (s : σ) (start : I p s) (schedule : List V) :
    let r := run rows update p s schedule
    r.value = schedule.foldl (visit rows update) (p, s) ∧
    I r.value.1 r.value.2 ∧
    r.cost + remaining rows r.value.1 ≤ remaining rows p + schedule.length := by
  have localStep (q : Finset V × σ) (v : V) (h : I q.1 q.2) :
      (step rows update q v).value = visit rows update q v ∧
      I (visit rows update q v).1 (visit rows update q v).2 ∧
      (step rows update q v).cost + remaining rows (visit rows update q v).1 ≤
        remaining rows q.1 + 1 := by
    by_cases hv : v ∈ q.1
    · have eq : remaining rows (q.1.erase v) + (rows v).length = remaining rows q.1 :=
        sum_erase_add _ (fun i => (rows i).length) hv
      simp only [step, visit, ite_eq_left hv, Measured.count_exact, Measured.bind, Measured.map]
      exact ⟨trivial, advance _ _ _ h hv, by omega⟩
    · simp [step, visit, hv, h, Nat.add_comm]
  have result := Measured.amortized (step rows update) (visit rows update)
    (fun q => I q.1 q.2) (fun q => remaining rows q.1) (fun _ => 1)
    localStep (p, s) start schedule
  simpa [run] using result

theorem pending_eq (p : Finset V) (s : σ) (schedule : List V) :
    (run rows update p s schedule).value.1 = p \ schedule.toFinset := by
  have eq := (run_spec rows update (fun _ _ => True) (by simp) p s trivial schedule).1
  rw [eq]
  clear eq
  induction schedule generalizing p s with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons]
    by_cases hv : v ∈ p
    · simp only [visit, ite_eq_left hv, ih]
      ext
      simp [and_assoc, and_left_comm]
    · simp only [visit, ite_eq_right hv, ih]
      ext x
      by_cases e : x = v
      · simp [e, hv]
      · simp [e]

end Expansion
end AlgorithmAnalysis.Bounds
