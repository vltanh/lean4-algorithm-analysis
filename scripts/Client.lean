module
public import AlgorithmAnalysis.Core
public meta import AlgorithmAnalysis.Core
public import AlgorithmAnalysis.Profile
public meta import AlgorithmAnalysis.Profile

/-!
# Client with a user-defined cost model

A classifier tests each item and records every positive result. Its two
charges can be priced after the run. A separate contract describes what
happens when alternative executions of a service can incur different costs.
-/

@[expose] public section
open AlgorithmAnalysis AlgorithmAnalysis.Bounds AlgorithmAnalysis.Profile
namespace Client

variable {α : Type}
inductive Event | test | record
  deriving DecidableEq, Fintype

def countIf (p : α → Bool) : List α → Joint Event ℕ
  | [] => .pure 0
  | x :: xs =>
    (Joint.atEvent .test (⟨p x,1⟩ : Measured Unit Bool)).bind fun yes =>
      if yes then (Joint.atEvent .record (⟨(),1⟩ : Measured Unit Unit)).bind fun _ =>
        (countIf p xs).map (· + 1)
      else countIf p xs

theorem countIf_spec (p : α → Bool) (xs : List α) :
    let z := countIf p xs
    z.value = (xs.filter p).length ∧ z.cost .test = xs.length ∧ z.cost .record = z.value := by
  induction xs with
  | nil => simp [countIf,Joint.pure]
  | cons x xs ih =>
    cases e : p x <;>
      simp [countIf,e,Joint.bind,Joint.atEvent,Joint.map,ih.1,ih.2.1,ih.2.2,
        Nat.add_comm]

def charge (w : Event → ℕ) (p : α → Bool) (xs : List α) :=
  (countIf p xs).charge Unit (price w)

theorem linear (w : Event → ℕ) (p : α → Bool) (l : Filter (List α)) :
    Verifies l (charge w p) (fun xs n => n = (xs.filter p).length) List.length := by
  refine ⟨fun xs => (countIf_spec p xs).1,?_⟩
  apply OrderBound.of_eventually (k := ∑ i, w i)
  apply Filter.Eventually.of_forall
  intro xs
  change (∑ i, w i * (countIf p xs).cost i) ≤ (∑ i, w i) * xs.length
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  obtain ⟨val,tests,hits⟩ := countIf_spec p xs
  cases i
  · exact tests.le
  · rw [hits,val]
    exact List.length_filter_le _ _

def weight : Event → ℕ
  | .test => 2
  | .record => 5

#guard (charge weight (· > 0) [2,0,1]).value == 2
#guard (charge weight (· > 0) [2,0,1]).cost == 16

def counts (u v : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then u else v

def alternatives : Finset (Fin 2 → ℕ) := {counts 2 0, counts 0 2}
def mixed : Finset (Fin 2 → ℕ) := {counts 1 1}

#guard score (price (counts 1 1)) mixed == score (price (counts 1 1)) alternatives
#guard !Blocks.test (counts 2 2) [0,1] mixed alternatives
#guard Blocks.test (counts 2 2) [0,1] mixed {counts 1 2}

def service : Network 3 (Fin 2) :=
  ⟨(· == 1),fun s => match s with
    | 0 => [(counts 1 0,0),(counts 0 1,1)]
    | 1 => []
    | 2 => [(counts 1 1,2)]⟩

#guard (service.peak 0).value 0 == .unbounded
#guard (service.peak 1).value 0 == .finite 1
#guard (service.peak 0).value 2 == .unreachable

end Client
