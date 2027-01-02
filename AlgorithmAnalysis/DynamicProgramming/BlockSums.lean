module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Data.Nat.Basic

/-! Prefix sums and contiguous blocks of nonnegative weights. -/
@[expose] public section
namespace AlgorithmAnalysis.BlockSums

def prefixes (xs : List ℕ) : ℕ → ℕ :=
  let a := (xs.scanl (· + ·) 0).toArray
  let n := xs.length
  fun i => a[min i n]?.getD 0

theorem prefix_eq (xs : List ℕ) (i : ℕ) : prefixes xs i = (xs.take i).sum := by
  dsimp only [prefixes]
  rw [List.getElem?_toArray,List.getElem?_scanl,ite_eq_left (min_le_right _ _),
    Option.getD_some,← List.sum_eq_foldl,← List.take_take,List.take_length]

theorem prefixes_mono (xs : List ℕ) : Monotone (prefixes xs) := by
  intro i j le
  have eq := (xs.take j).sum_take_add_sum_drop i
  rw [List.take_take,min_eq_left le] at eq
  rw [prefix_eq,prefix_eq]
  omega

/-- The half-open interval from i up to j. -/
def block (xs : List ℕ) (i j : ℕ) := (xs.take j).drop i

variable {i k j : ℕ} {xs : List ℕ}

theorem length (h : j ≤ xs.length) : (block xs i j).length = j-i := by
  rw [block,List.length_drop,List.length_take,min_eq_left h]

theorem take_block (xs : List ℕ) (le : i ≤ j) :
    xs.take i ++ block xs i j = xs.take j := by
  have eq := List.take_append_drop i (xs.take j)
  rw [List.take_take,min_eq_left le] at eq
  exact eq

theorem sum (xs : List ℕ) (le : i ≤ j) :
    prefixes xs j - prefixes xs i = (block xs i j).sum := by
  rw [prefix_eq,prefix_eq,← take_block xs le,List.sum_append,Nat.add_sub_cancel_left]

theorem split (xs : List ℕ) (ik : i ≤ k) (kj : k ≤ j) :
    block xs i k ++ block xs k j = block xs i j := by
  have e := List.take_append_drop (k-i) (block xs i j)
  rw [block,List.take_drop,Nat.add_sub_of_le ik,List.take_take,min_eq_left kj,
    List.drop_drop,Nat.add_sub_of_le ik] at e
  exact e

end AlgorithmAnalysis.BlockSums
