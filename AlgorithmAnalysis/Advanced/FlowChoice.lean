module
public import Mathlib.Tactic.Linarith

/-! The four-vertex Ford–Fulkerson example. All four simple residual
source-to-sink paths are represented. The middle arc has capacity one. -/

@[expose] public section
namespace AlgorithmAnalysis.Diamond

structure Flow where
  sa : ℕ
  sb : ℕ
  ab : ℕ
  at' : ℕ
  bt : ℕ

def flat (i : ℕ) : Flow := ⟨i,i,0,i,i⟩

def value (f : Flow) := f.sa + f.sb

def Feasible (u : ℕ) (f : Flow) : Prop :=
  f.sa ≤ u ∧ f.sb ≤ u ∧ f.ab ≤ 1 ∧ f.at' ≤ u ∧ f.bt ≤ u ∧
    f.sa = f.at' + f.ab ∧ f.sb + f.ab = f.bt

inductive Path | left | right | forward | backward

def bottleneck (u : ℕ) (f : Flow) : Path → ℕ
  | .left => min (u-f.sa) (u-f.at')
  | .right => min (u-f.sb) (u-f.bt)
  | .forward => min (min (u-f.sa) (1-f.ab)) (u-f.bt)
  | .backward => min (min (u-f.sb) f.ab) (u-f.at')

def send (f : Flow) (d : ℕ) : Path → Flow
  | .left => {f with sa := f.sa+d, at' := f.at'+d}
  | .right => {f with sb := f.sb+d, bt := f.bt+d}
  | .forward => {f with sa := f.sa+d, ab := f.ab+d, bt := f.bt+d}
  | .backward => {f with sb := f.sb+d, ab := f.ab-d, at' := f.at'+d}

theorem augment (u : ℕ) (f : Flow) (ok : Feasible u f) (p : Path) :
    let d := bottleneck u f p
    Feasible u (send f d p) ∧ value (send f d p) = value f + d := by
  cases p <;> simp only [Feasible, bottleneck, send, value] at * <;> omega

inductive Run (u : ℕ) : ℕ → Flow → Prop
  | start : Run u 0 (flat 0)
  | step {n f} (prev : Run u n f) (p : Path) (d : ℕ)
      (amount : bottleneck u f p = d) (pos : 0 < d) : Run u (n+1) (send f d p)

theorem bound {u n : ℕ} {f : Flow} (h : Run u n f) :
    Feasible u f ∧ n ≤ value f ∧ value f ≤ 2*u := by
  induction h with
  | start => simp [flat, Feasible, value]
  | step prev p d amount pos ih =>
    have a := augment u _ ih.1 p
    dsimp only at a
    rw [amount] at a
    exact ⟨a.1, by omega, by have := a.1; unfold Feasible at this; unfold value; omega⟩

theorem alternating (u i : ℕ) (h : i ≤ u) : Run u (2*i) (flat i) := by
  induction i with
  | zero => exact .start
  | succ i ih =>
    have a := (ih (by omega)).step .forward 1 (by simp [bottleneck,flat]; omega) (by decide)
    have b := a.step .backward 1 (by simp [bottleneck,flat,send]; omega) (by decide)
    rw [Nat.mul_succ]
    exact b

theorem extremes (u : ℕ) (pos : 0 < u) :
    Run u 2 (flat u) ∧ Run u (2*u) (flat u) ∧ value (flat u) = 2*u ∧
    (∀ f, Feasible u f → value f ≤ value (flat u)) ∧
    (∀ n f, Run u n f → value f = 2*u → 2 ≤ n ∧ n ≤ 2*u) := by
  refine ⟨?_, alternating u u (by omega), by simp [value, flat, two_mul], ?_, ?_⟩
  · have a := (Run.start (u := u)).step .left u (by simp [bottleneck, flat]) pos
    simpa [send, flat] using a.step .right u (by simp [bottleneck, flat, send]) pos
  · intro f ok
    simp only [Feasible, value, flat] at *
    omega
  · intro n f run opt
    have b := bound run
    constructor
    · cases run with
      | start => simp [value,flat] at opt; omega
      | step prev p d amount _ =>
        cases prev with
        | start =>
          cases p <;> simp [bottleneck,send,flat,value] at amount opt <;> omega
        | step => omega
    · omega

end AlgorithmAnalysis.Diamond
