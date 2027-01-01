module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Tactic.Ring

/-! Batched polynomial evaluation on a radix-two grid. A butterfly
produces both outputs and is materialized once. -/

@[expose] public section
namespace AlgorithmAnalysis.RadixTwo
open Finset
variable {R : Type} [CommRing R]

def eval (c : ℕ → R) (n : ℕ) (x : R) := ∑ i ∈ range n, c i * x^i

theorem parity (c : ℕ → R) (n : ℕ) (x : R) :
    eval c (2*n) x = eval (fun i => c (2*i)) n (x^2) +
      x * eval (fun i => c (2*i+1)) n (x^2) := by
  unfold eval
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      pow_mul, pow_succ]
    ring

structure Grid (z : ℕ → ℕ → R) : Prop where
  square : ∀ k i, i < 2^k → (z (k+1) i)^2 = z k i
  opposite : ∀ k i, i < 2^k → z (k+1) (i+2^k) = -z (k+1) i

inductive Butterfly
variable (z : ℕ → ℕ → R)

def fft : ℕ → (ℕ → R) → Measured Butterfly (ℕ → R)
  | 0,c => ⟨fun _ => c 0,0⟩
  | k+1,c =>
    let e := fft k (fun i => c (2*i))
    let o := fft k (fun i => c (2*i+1))
    let v := Measured.materialize Butterfly fun i : Fin (2^k) =>
      let u := e.value i
      let w := z (k+1) i * o.value i
      (u+w,u-w)
    ⟨fun i => if h : i < 2^k then (v.value ⟨i,h⟩).1
      else if g : i-2^k < 2^k then (v.value ⟨i-2^k,g⟩).2 else 0,
     e.cost + o.cost + v.cost⟩

theorem correct (grid : Grid z) (k : ℕ) (c : ℕ → R) (i : ℕ) (hi : i < 2^k) :
    (fft z k c).value i = eval c (2^k) (z k i) := by
  induction k generalizing c i with
  | zero => simp [fft,eval]
  | succ k ih =>
    simp only [fft, Measured.materialize_exact]
    simp only [cache_at]
    rw [pow_succ' 2 k, parity]
    split
    · rename_i h
      rw [ih _ _ h, ih _ _ h, grid.square k i h]
    · rename_i h
      rw [pow_succ] at hi
      have b : i-2^k < 2^k := by omega
      rw [dite_eq_left b, ih _ _ b, ih _ _ b]
      have eq : z (k+1) i = -z (k+1) (i-2^k) := by
        simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt h)] using grid.opposite k _ b
      rw [eq, neg_sq, grid.square k _ b, neg_mul, sub_eq_add_neg]

theorem cost (k : ℕ) (c : ℕ → R) : 2 * (fft z k c).cost = k * 2^k := by
  induction k generalizing c with
  | zero => simp [fft]
  | succ k ih =>
    simp only [fft, Measured.materialize_exact]
    simp only [mul_add, ih]
    ring

end AlgorithmAnalysis.RadixTwo
