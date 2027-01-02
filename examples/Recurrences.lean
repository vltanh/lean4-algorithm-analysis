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

/- With an order cap of five, the alternating prefix can continue with
any field element. A seventh term of one forces the alternating tail. -/
def alternating (i : ℕ) : ZMod 17 := if i % 2 = 0 then 1 else 0
#guard (learn (sample alternating 6)).value.order == 2
#guard (learn (sample alternating 7)).value.order == 2

theorem alternating_order {n : ℕ} (hn : 3 ≤ n) :
    (learn (sample alternating n)).value.order = 2 := by
  obtain ⟨h,least⟩ := shortest alternating n
  have two : Agrees ![1,0] alternating n := by
    intro i _
    simp [Fin.sum_univ_two, alternating, Nat.add_mod_right]
  have lower {d : ℕ} {v : Fin d → ZMod 17} (hv : Agrees v alternating n) : 2 ≤ d := by
    match d with
    | 0 => simpa [alternating] using hv 0 (by omega)
    | 1 => simpa [alternating] using hv 1 (by omega)
    | _+2 => omega
  exact le_antisymm (least _ _ two) (lower h)

example : ArbitraryBlock alternating 6 5 1 := by
  have order := alternating_order (n := 6) (by decide)
  exact (block_iff (order.le.trans (by decide : 2 ≤ 5)) (by decide : 0 < 1)).mpr (by omega)

example (a : ℕ → ZMod 17) (v : Fin 5 → ZMod 17) (h : Generates v a)
    (p : sample a 7 = sample alternating 7) (i : ℕ) :
    (predict (sample alternating 7) i).value = a i := by
  rw [← p]
  have order := alternating_order (n := 7) (by decide)
  exact (predict_at h (show (learn (sample a 7)).value.order + 5 ≤ 7 by rw [p, order]) i).1

/- The order bound concerns the entire sequence, including unseen terms. -/
example (a : ℕ → ZMod 17) (v : Fin 2 → ZMod 17) (h : Generates v a) (i : ℕ) :
    (predict (sample a 4) i).value = a i :=
  (predict_spec h (show 2*2 ≤ 4 by decide) i).1

end Recurrences
