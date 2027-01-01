module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Fib.Basic

/-! Exact counts for tabulation and tree dynamic programming. -/

@[expose] public section
namespace AlgorithmAnalysis
namespace FibTable

inductive Calls
inductive Additions

def naive : ℕ → Measured Calls ℕ
  | 0 => ⟨0, 1⟩
  | 1 => ⟨1, 1⟩
  | n + 2 =>
    let a := naive n
    let b := naive (n+1)
    ⟨a.value + b.value, a.cost + b.cost + 1⟩

theorem naive_exact : ∀ n, (naive n).value = Nat.fib n ∧
    (naive n).cost + 1 = 2 * Nat.fib (n+1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    obtain ⟨a, b⟩ := naive_exact n
    obtain ⟨c, d⟩ := naive_exact (n+1)
    simp only [naive, a, c]
    constructor
    · exact Nat.fib_add_two.symm
    · rw [@Nat.fib_add_two (n+1)]
      omega

/-- Keep the most recent two entries of the bottom-up table. -/
def pair : ℕ → Measured Additions (ℕ × ℕ)
  | 0 => ⟨(0, 1), 0⟩
  | n + 1 =>
    let a := pair n
    ⟨(a.value.2, a.value.1 + a.value.2), a.cost + 1⟩

theorem pair_exact (n : ℕ) :
    (pair n).value = (Nat.fib n, Nat.fib (n+1)) ∧ (pair n).cost = n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [pair, ih.1, ih.2, Nat.fib_add_two]

def tabulate : ℕ → Measured Additions ℕ
  | 0 => ⟨0, 0⟩
  | n+1 => (pair n).map Prod.snd

theorem tabulate_exact (n : ℕ) :
    (tabulate n).value = Nat.fib n ∧ (tabulate n).cost = n - 1 := by
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n => simp [tabulate, Measured.map, (pair_exact n).1, (pair_exact n).2]

end FibTable

namespace TreePacking

inductive Tree
  | nil
  | node (weight : Int) (left right : Tree)

def size : Tree → ℕ
  | .nil => 0
  | .node _ l r => size l + size r + 1

/-- A witness chooses whether to take the root. The flag forbids taking
the root when its parent was taken. Negative weights are allowed. -/
def attainable : Tree → Bool → Int → Prop
  | .nil, _, z => z = 0
  | .node w l r, allow, z =>
    (∃ a b, attainable l true a ∧ attainable r true b ∧ z = a + b) ∨
    (allow = true ∧ ∃ a b, attainable l false a ∧ attainable r false b ∧ z = w + a + b)

inductive Comparisons

def solve : Tree → Measured Comparisons (Int × Int)
  | .nil => ⟨(0, 0), 0⟩
  | .node w l r =>
    let a := solve l
    let b := solve r
    let skip := a.value.1 + b.value.1
    let take := w + a.value.2 + b.value.2
    ⟨(max skip take, skip), a.cost + b.cost + 1⟩

def Best (t : Tree) (allow : Bool) (v : Int) : Prop :=
  attainable t allow v ∧ ∀ z, attainable t allow z → z ≤ v

theorem solve_exact (t : Tree) : Best t true (solve t).value.1 ∧
    Best t false (solve t).value.2 ∧ (solve t).cost = size t := by
  induction t with
  | nil => simp [Best, solve, attainable, size]
  | node w l r hl hr =>
    obtain ⟨⟨la, lb⟩, ⟨lc, ld⟩, le⟩ := hl
    obtain ⟨⟨ra, rb⟩, ⟨rc, rd⟩, re⟩ := hr
    simp only [Best, solve, attainable, size, le, re]
    refine ⟨⟨?_, ?_⟩, ⟨Or.inl ⟨_, _, la, ra, rfl⟩, ?_⟩, trivial⟩
    · rcases le_total ((solve l).value.1 + (solve r).value.1)
          (w + (solve l).value.2 + (solve r).value.2) with h | h
      · exact Or.inr ⟨trivial, _, _, lc, rc, max_eq_right h⟩
      · exact Or.inl ⟨_, _, la, ra, max_eq_left h⟩
    · rintro _ (⟨a,b,ha,hb,rfl⟩ | ⟨_,a,b,ha,hb,rfl⟩)
      · exact le_max_of_le_left (add_le_add (lb a ha) (rb b hb))
      · exact le_max_of_le_right (add_le_add (add_le_add_right (ld a ha) _) (rd b hb))
    · rintro _ (⟨a,b,ha,hb,rfl⟩ | ⟨h,_⟩)
      · exact add_le_add (lb a ha) (rb b hb)
      · cases h

end TreePacking
end AlgorithmAnalysis
