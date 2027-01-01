module
public import AlgorithmAnalysis.Core.History
public import AlgorithmAnalysis.Core.Minimize
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

/-! One prefix table for line breaking and dictionary segmentation.
The oracle receives a half-open interval and may forbid it. -/

@[expose] public section
namespace AlgorithmAnalysis.Breaks
open Measured Minimize

abbrev Entry := ℤ × ℕ
variable (price : ℕ → ℕ → Option ℤ)

inductive Plan : ℕ → Entry → Prop
  | start : Plan 0 (0,0)
  | last {i j : ℕ} {s : Entry} {p : ℤ} (prior : Plan i s) (lt : i < j)
      (ok : price i j = some p) : Plan j (s.1+p,i)

def attempt {n} (v : Vector (Option Entry) n) (i : Fin n) : Option Entry :=
  (price i n).bind fun p => v[i].map fun s => (s.1+p,i.val)

def cell (n) (v : Vector (Option Entry) n) : Measured Trial (Option Entry) :=
  if n = 0 then ⟨some (0,0),0⟩ else run Prod.fst (attempt price v) (List.finRange n)

def correct (n : ℕ) := Optimal Prod.fst (Plan price n)

theorem cell_spec (n : ℕ) (v : Vector (Option Entry) n) (h : Entries (correct price) v) :
    (cell price n v).cost = n ∧ correct price n (cell price n v).value := by
  unfold cell
  split
  · subst n
    refine ⟨rfl, ?_, ?_⟩
    · intro s e; cases e; exact .start
    · intro s p
      cases p with
      | start => exact ⟨_,rfl,le_rfl⟩
      | last _ lt => omega
  · rename_i pos
    obtain ⟨cost, opt⟩ := run_spec Prod.fst (attempt price v) (List.finRange n)
    refine ⟨by simpa using cost, opt.transfer ?_ ?_⟩
    · rintro y ⟨i,_,a⟩
      obtain ⟨p,hp,hv⟩ := Option.bind_eq_some_iff.mp a
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hv
      exact .last ((h i i.isLt).sound x hx) i.isLt hp
    · intro y p
      cases p with
      | start => contradiction
      | @last i j s w prior lt ok =>
        obtain ⟨x,hx,le⟩ := (h i lt).least s prior
        refine ⟨(x.1+w,i), ⟨⟨i,lt⟩,by simp,?_⟩,add_le_add_left le _⟩
        simp [attempt,ok,hx]

def table (n : ℕ) := fill (cell price) (n+1)

theorem exact (n : ℕ) :
    2 * (table price n).cost = n * (n+1) ∧
    Entries (correct price) (table price n).value := by
  obtain ⟨c,h⟩ := fill_exact (cell price) (correct price) id (cell_spec price) (n+1)
  refine ⟨?_,h⟩
  unfold table
  rw [c]
  clear c h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [id]
    ring

def dictionary (word : ℕ → ℕ → Bool) (i j : ℕ) : Option ℤ :=
  if word i j then some 1 else none

theorem segment (word : ℕ → ℕ → Bool) (n : ℕ) :
    ((table (dictionary word) n).value[n] = none ↔ ¬ ∃ s, Plan (dictionary word) n s) ∧
    2 * (table (dictionary word) n).cost = n * (n+1) :=
  ⟨((exact _ n).2 n (by omega)).none_iff,(exact _ n).1⟩

/-- Each of the n internal gaps of n+1 symbols can independently be cut. -/
theorem cuts (n : ℕ) : Fintype.card (Fin n → Bool) = 2^n := by simp

end AlgorithmAnalysis.Breaks
