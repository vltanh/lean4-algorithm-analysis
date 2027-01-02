module
public import AlgorithmAnalysis.Arithmetic.SequencePrediction
public import Mathlib.Algebra.Field.ZMod
public meta import AlgorithmAnalysis.Arithmetic.SequencePrediction
public meta import Mathlib.Algebra.Field.ZMod

/-! # Discovering a recurrence from a finite sequence -/
@[expose] public section
namespace Recurrences
open AlgorithmAnalysis RecurrenceDiscovery SequencePrediction

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/- These samples begin a Fibonacci sequence. The first window does
not require a recurrence, so the fit is tested from index two. -/
def data : Fin 4 → ZMod 17 := ![0,1,1,2]
def fitted := learn data
#guard fitted.value.order == 2
#guard List.ofFn (coefficients fitted.value) == [1,1]
#guard fitted.cost == 16
#guard (predict data 40).value == 3
#guard (predict data 40).cost == 66

/- A late first nonzero term forces a long order even if earlier
entries admit the zero recurrence. -/
#guard (learn (fun _ : Fin 5 => (0 : ZMod 17))).value.order == 0
#guard (learn (![0,0,0,0,1] : Fin 5 → ZMod 17)).value.order == 5

/- The order bound concerns the entire sequence, including unseen terms. -/
example (a : ℕ → ZMod 17) (v : Fin 2 → ZMod 17) (h : Generates v a) (i : ℕ) :
    (predict (sample a 4) i).value = a i :=
  (predict_spec h (show 2*2 ≤ 4 by decide) i).1

end Recurrences
