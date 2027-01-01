module
public import AlgorithmAnalysis.Core.History
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

/-! CYK for nonempty spans. Rows are indexed by length minus one.
Each row has one position per starting index. Overlong cells are padded
and never read while evaluating valid spans. -/

@[expose] public section
namespace AlgorithmAnalysis.CYK
open Measured Finset

abbrev Layer (n v : ℕ) := Fin n → Fin v → Bool
abbrev Rules (v : ℕ) := Fin v → List (Fin v × Fin v)
inductive Test
variable {n v : ℕ} (leaf : Layer n v) (rules : Rules v)

/-- The leaf table records which nonterminals produce each input symbol. -/
inductive Derives : ℕ → Fin n → Fin v → Prop
  | terminal {i a} (ok : leaf i a = true) : Derives 0 i a
  | branch {k i a b c} (j : Fin k) (h : i.val+j.val+1 < n)
      (rule : (b,c) ∈ rules a) (l : Derives j.val i b)
      (r : Derives (k-1-j.val) ⟨i.val+j.val+1,h⟩ c) : Derives k i a

def splitAt {k : ℕ} (prior : Vector (Layer n v) k) (i : Fin n) (j : Fin k)
    (bc : Fin v × Fin v) : Bool :=
  if h : i.val+j.val+1 < n then
    prior[j] i bc.1 && (prior[k-1-j.val]'(by omega)) ⟨i.val+j.val+1,h⟩ bc.2
  else false

def trials {k : ℕ} (prior : Vector (Layer n v) k) (i : Fin n) (a : Fin v) :=
  (List.finRange k).flatMap fun j => (rules a).map (splitAt prior i j)

def cell (k : ℕ) (prior : Vector (Layer n v) k) (i : Fin n) (a : Fin v) :
    Measured Test Bool :=
  let results := trials rules prior i a
  ⟨(decide (k = 0) && leaf i a) || results.any id, results.length⟩

def row (k : ℕ) (prior : Vector (Layer n v) k) :=
  tabulate fun i => tabulate (cell leaf rules k prior i)

def valid (k : ℕ) (r : Layer n v) := ∀ i a, r i a = true ↔ Derives leaf rules k i a

theorem cell_ok (k : ℕ) (prior : Vector (Layer n v) k)
    (ok : Entries (valid leaf rules) prior) (i : Fin n) (a : Fin v) :
    (cell leaf rules k prior i a).value = true ↔ Derives leaf rules k i a := by
  simp only [cell,trials,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and,id_eq]
  constructor
  · rintro (⟨rfl,h⟩ | ⟨_,⟨j,bc,e,rfl⟩,h⟩)
    · exact .terminal h
    · unfold splitAt at h
      split at h
      · rename_i b
        obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
        exact .branch j b e ((ok j j.isLt i _).mp hl)
          ((ok (k-1-j.val) (by omega) _ _).mp hr)
      · contradiction
  · intro h
    cases h with
    | terminal p => exact .inl ⟨rfl,p⟩
    | branch j h e l r =>
      refine .inr ⟨_,⟨j,_,e,rfl⟩,?_⟩
      rw [splitAt,dite_eq_left h,Bool.and_eq_true_iff]
      exact ⟨(ok j j.isLt _ _).mpr l,(ok _ (by omega) _ _).mpr r⟩

theorem trials_length (k : ℕ) (prior : Vector (Layer n v) k) (i : Fin n) (a : Fin v) :
    (trials rules prior i a).length = k * (rules a).length := by
  simp [trials]

def binary := ∑ a, (rules a).length

theorem row_spec (k : ℕ) (prior : Vector (Layer n v) k)
    (ok : Entries (valid leaf rules) prior) :
    (row leaf rules k prior).cost = n * (k * binary rules) ∧
    valid leaf rules k (row leaf rules k prior).value := by
  constructor
  · simp only [row,tabulate_cost,cell,trials_length,← mul_sum,binary]
    simp
    ring
  · simp only [valid,row,tabulate_value]
    exact cell_ok leaf rules k prior ok

def chart := fill (row leaf rules) n

theorem exact :
    (chart leaf rules).cost = n * (n.choose 2 * binary rules) ∧
    Entries (valid leaf rules) (chart leaf rules).value := by
  obtain ⟨c,h⟩ := fill_exact _ _ _ (row_spec leaf rules) n
  refine ⟨?_,h⟩
  unfold chart
  rw [c,← mul_sum,← sum_mul,sum_range_id,Nat.choose_two_right]

theorem storage (n v : ℕ) : Fintype.card (Fin n × Fin n × Fin v) = v*n^2 := by
  simp
  ring

end AlgorithmAnalysis.CYK
