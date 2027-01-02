module
public import AlgorithmAnalysis.DynamicProgramming.MaskTable

/-!
# Counting perfect matchings by subsets

A permutation lists the column assigned to each row of a square
Boolean matrix. A row in the subset table records how many completions
use precisely its remaining columns.
-/
@[expose] public section
namespace AlgorithmAnalysis.PerfectMatching
open MaskTable Finset
variable {n : ℕ}

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def edge (a : Matrix n) (i : ℕ) (x : Fin n) := if h : i < n then a ⟨i,h⟩ x else false

def allowed (a : Matrix n) : ℕ → List (Fin n) → Bool
  | _,[] => true
  | i,x::xs => edge a i x && allowed a (i+1) xs

theorem allowed_iff (a : Matrix n) (i : ℕ) (xs : List (Fin n)) :
    allowed a i xs ↔ ∀ j (h : j < xs.length), edge a (i+j) xs[j] = true := by
  induction xs generalizing i with
  | nil => simp [allowed]
  | cons x xs ih =>
    rw [allowed,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,tail⟩ (_ | j) lt
      · exact head
      · simpa [Nat.add_assoc,Nat.add_comm 1] using tail j (Nat.lt_of_succ_lt_succ lt)
    · exact fun h => ⟨h 0 (by simp),fun j lt => by
        simpa [Nat.add_assoc,Nat.add_comm 1] using h (j+1) (Nat.succ_lt_succ lt)⟩

def matchings (a : Matrix n) :=
  (orders univ).filter fun xs => allowed a 0 xs

theorem mem_matchings {a : Matrix n} {xs : List (Fin n)} :
    xs ∈ matchings a ↔ xs.Perm (List.finRange n) ∧
      ∀ i (hi : i < xs.length), edge a i xs[i] = true := by
  simp [matchings,all_orders,allowed_iff]

def row (a : Matrix n) : Rule Minimize.Trial n ℕ := fun s prev =>
  if s = ∅ then .pure 1 else
    collect s (fun x => if edge a (n-s.card) x then prev x else 0)

def count (a : Matrix n) := solve 0 (row a)

def total (a : Matrix n) (s : Mask n) :=
  ∑ xs ∈ orders s, if allowed a (n-s.card) xs then 1 else 0

theorem row_spec (a : Matrix n) (s : Mask n) (prev : Fin n → ℕ)
    (h : ∀ x ∈ s, prev x = total a (s.erase x)) :
    (row a s prev).value = total a s ∧ (row a s prev).cost = 1*s.card := by
  by_cases empty : s = ∅
  · subst s; simp [row,total,Measured.pure,allowed,-sum_boole]
  rw [row,ite_eq_right empty]
  obtain ⟨eq,c⟩ := collect_spec s (fun x => if edge a (n-s.card) x then prev x else 0)
  refine ⟨eq.trans ?_,by simpa using c⟩
  rw [total,split_orders s empty]
  apply sum_congr rfl
  intro i mem
  have size : n - (s.erase i).card = n - s.card + 1 := by
    rw [card_erase_of_mem mem]
    have := card_pos.mpr (show s.Nonempty from ⟨i,mem⟩)
    have le : s.card ≤ n := by simpa using card_le_univ s
    omega
  rw [h _ mem]
  cases e : edge a (n-s.card) i <;> simp [allowed,e,total,size]

theorem count_spec (a : Matrix n) :
    (count a).value = (matchings a).card ∧ (count a).cost = n*2^(n-1) := by
  obtain ⟨val,cost⟩ := solve_spec 0 (row a) 1 (fun s k => k = total a s) (row_spec a)
  refine ⟨val.trans ?_,by simpa [count] using cost⟩
  simp [total,matchings]

end AlgorithmAnalysis.PerfectMatching
