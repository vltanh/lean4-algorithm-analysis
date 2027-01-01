module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Tactic.Linarith

/-! Capacity changes and rank collisions. Payloads are immaterial to either trace. -/

@[expose] public section
namespace AlgorithmAnalysis
namespace Doubling

inductive Copies

/-- Value = allocated capacity. A full buffer copies every old entry. -/
def run : ℕ → Measured Copies ℕ
  | 0 => ⟨1, 0⟩
  | n+1 =>
    let s := run n
    if n = s.value then ⟨2*n, s.cost + n⟩ else s

theorem invariant (n : ℕ) : (run n).cost + 1 = (run n).value ∧
    n ≤ (run n).value ∧ (run n).value ≤ max 1 (2*n-2) ∧
    ∃ j : ℕ, (run n).value = 2^j := by
  induction n with
  | zero => exact ⟨rfl, by decide, by decide, 0, rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,j,d⟩ := ih
    rw [run]
    dsimp
    split
    · dsimp
      refine ⟨by omega, by omega, by omega, j+1, ?_⟩
      rw [pow_succ, ← d]
      omega
    · exact ⟨a, by omega, by omega, j, d⟩

theorem strict (n : ℕ) (h : 0 < n) : (run n).cost < 2*n := by
  have := invariant n
  omega

theorem full (k : ℕ) : (run (2^k)).value = 2^k := by
  obtain ⟨_,h,b,j,e⟩ := invariant (2^k)
  by_cases hj : j ≤ k
  · exact Nat.le_antisymm (e ▸ Nat.pow_le_pow_right (by decide) hj) h
  · have p := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ j by omega)
    rw [pow_succ] at p
    have : 0 < 2^k := Nat.two_pow_pos _
    omega

/-- A single append costs the old capacity. These prefixes attain 2n−3 copies. -/
theorem spike (k : ℕ) : (run (2^k + 1)).cost = (run (2^k)).cost + 2^k ∧
    (run (2^k + 1)).cost + 1 = 2 * 2^k := by
  have h := (invariant (2^k)).1
  rw [full] at h
  simp [run, full]
  omega

end Doubling

namespace RankCarry

inductive Links

/-- One bit per binomial rank. A collision links two equal ranks
and carries a single tree to the next rank. -/
def insert : List Bool → Measured Links (List Bool)
  | [] => ⟨[true], 0⟩
  | false :: xs => ⟨true :: xs, 0⟩
  | true :: xs =>
    let t := insert xs
    ⟨false :: t.value, t.cost + 1⟩

def mass : List Bool → ℕ
  | [] => 0
  | x :: xs => 2 * mass xs + x.toNat

def ones : List Bool → ℕ
  | [] => 0
  | x :: xs => ones xs + x.toNat

def pop : ℕ → ℕ
  | 0 => 0
  | n+1 => pop ((n+1)/2) + (n+1)%2

theorem pop_mass (xs : List Bool) : pop (mass xs) = ones xs := by
  induction xs with
  | nil => exact pop.eq_1
  | cons b xs ih =>
    rw [mass, ones, ← ih]
    generalize mass xs = m
    cases h : 2*m + b.toNat with
    | zero =>
      rw [pop]
      have hm : m = 0 := by omega
      rw [hm, pop]
      omega
    | succ n =>
      rw [pop, show (n+1)/2 = m by cases b <;> simp at * <;> omega]
      congr 1
      cases b <;> simp at * <;> omega

theorem insert_exact (xs : List Bool) : mass (insert xs).value = mass xs + 1 ∧
    (insert xs).cost + ones (insert xs).value = ones xs + 1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => cases b <;> simp [insert, mass, ones] ; omega

def build : ℕ → Measured Links (List Bool)
  | 0 => ⟨[], 0⟩
  | n+1 => (build n).bind insert

theorem build_exact (n : ℕ) : mass (build n).value = n ∧ (build n).cost + pop n = n := by
  induction n with
  | zero => exact ⟨rfl, by simp [build, pop]⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := insert_exact (build n).value
    rw [ih.1] at a
    have h := pop_mass (build n).value
    rw [ih.1] at h
    simp only [build, Measured.bind, ← a, pop_mass, eq_self, true_and]
    have := ih.2
    omega

end RankCarry
end AlgorithmAnalysis
