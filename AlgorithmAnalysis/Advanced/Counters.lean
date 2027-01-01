module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! The Misra–Gries summary as a sparse map (zero means absent).
The count of cancellation steps is ghost state. -/

@[expose] public section
namespace AlgorithmAnalysis.MisraGries
open Finset
variable {K : Type} [Fintype K] [DecidableEq K]

def live (c : K → ℕ) := univ.filter fun x => 0 < c x

def bump (c : K → ℕ) (x y : K) := c y + if x = y then 1 else 0

def lower (c : K → ℕ) (y : K) := c y - 1

omit [DecidableEq K] in
theorem removed (c : K → ℕ) : (∑ x, lower c x) + (live c).card = ∑ x, c x := by
  have eq : (live c).card = ∑ x, if 0 < c x then 1 else 0 := by simp [live]
  rw [eq,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by unfold lower; split <;> omega

variable (k : ℕ)

/-- As in a right fold, the head is the most recent arrival. -/
def run : List K → (K → ℕ) × ℕ
  | [] => (fun _ => 0,0)
  | x::xs =>
    let s := run xs
    if 0 < s.1 x ∨ (live s.1).card + 1 < k then (bump s.1 x,s.2)
    else (lower s.1,s.2+1)

theorem invariant (pos : 0 < k) (xs : List K) :
    let (c,d) := run k xs
    (live c).card < k ∧ (∑ y, c y) + k*d = xs.length ∧
      ∀ y, c y ≤ xs.count y ∧ xs.count y ≤ c y + d := by
  induction xs with
  | nil => simp [run,live,pos]
  | cons x xs ih =>
    rw [run]
    generalize run k xs = s at *
    rcases s with ⟨c,d⟩
    dsimp only at *
    obtain ⟨a,b,h⟩ := ih
    split <;> dsimp only [List.length_cons]
    · rename_i ok
      have sub : live (bump c x) ⊆ insert x (live c) := by
        intro y hy
        by_cases e : x = y
        · simp [e]
        · simp [live,bump,e] at hy
          exact mem_insert_of_mem (by simp [live,hy])
      have card := card_le_card sub
      refine ⟨?_,?_,?_⟩
      · rcases ok with z | z
        · rw [insert_eq_of_mem (by simp [live,z])] at card
          omega
        · have := card_insert_le x (live c)
          omega
      · simp [bump,sum_add_distrib]
        omega
      · intro y
        have := h y
        by_cases e : x = y <;> simp [bump,e] <;> omega
    · rename_i bad
      have eq := removed c
      refine ⟨?_,?_,?_⟩
      · apply lt_of_le_of_lt _ a
        apply card_le_card
        intro y hy
        simp [live,lower] at hy ⊢
        omega
      · rw [Nat.mul_succ]
        omega
      · intro y
        have := h y
        by_cases e : x = y
        · subst y
          simp [lower]
          omega
        · simp [lower,e]
          omega

theorem heavy (pos : 0 < k) (xs : List K) :
    (live (run k xs).1).card ≤ k-1 ∧
      ∀ y, xs.length < k * xs.count y → y ∈ live (run k xs).1 := by
  obtain ⟨a,b,h⟩ := invariant k pos xs
  refine ⟨by omega,?_⟩
  intro y f
  simp only [live, mem_filter, mem_univ, true_and]
  by_contra bad
  have le : xs.count y ≤ (run k xs).2 := by have := h y; omega
  have := Nat.mul_le_mul_left k le
  omega

end AlgorithmAnalysis.MisraGries
