module
public import AlgorithmAnalysis.DataStructures.SmallToLarge
public import Mathlib.Tactic.Ring
public meta import AlgorithmAnalysis.DataStructures.SmallToLarge

/-! # How often can one color move?

Follow color zero in a sequence of smaller-to-larger merges. The destination
contains at least d more keys than the source and lacks zero. At d = 0
ties favor moving the source. At d = 1 every destination is strictly
larger. Other colors can overlap, keeping the growth additive.
-/
@[expose] public section
namespace ColorTransfers
open AlgorithmAnalysis.SmallToLarge Finset
open Std (HashSet)

/-- The sets being merged come from disjoint parts of the input. -/
structure Trace where
  colors : HashSet ℕ
  items : ℕ
  moves : ℕ

def palette (a b : ℕ) : HashSet ℕ := (transfer ∅ (List.range' a (b-a))).value

theorem palette_spec (a b : ℕ) : Represents (palette a b) (Ico a b) := by
  have e : Represents (∅ : HashSet ℕ) ∅ := ⟨by simp, by simp⟩
  have h : (List.range' a (b-a)).toFinset = Ico a b := by
    ext i
    simp only [List.mem_toFinset,List.mem_range'_1,mem_Ico]
    omega
  simpa [palette,h] using (transfer_spec e (List.range' a (b-a))).1

/-- At step j the incoming set consists of the colors from 1 through (d+1)j. -/
def trace (d : ℕ) : ℕ → Trace
  | 0 => ⟨palette 0 1,1,0⟩
  | k + 1 =>
    let h := trace d k
    let t := palette 1 ((d+1)*(k+1)+1)
    let success := h.colors.size + d ≤ t.size ∧ 0 ∈ h.colors ∧ 0 ∉ t
    ⟨(merge h.colors t).value, h.items + t.size, h.moves + if success then 1 else 0⟩

theorem trace_spec (d k : ℕ) :
    Represents (trace d k).colors (range ((d+1)*k+1)) ∧
    2*(trace d k).items = (d+1)*k*(k+1)+2 ∧ (trace d k).moves = k := by
  induction k with
  | zero => exact ⟨by simpa [trace] using palette_spec 0 1, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨rep,items,moves⟩ := ih
    have dst := palette_spec 1 ((d+1)*(k+1)+1)
    have srcSize := rep.2
    have dstSize := dst.2
    rw [card_range] at srcSize
    rw [Nat.card_Ico] at dstSize
    have inc : (d+1)*(k+1) = (d+1)*k + d + 1 := by ring
    have bigger : (trace d k).colors.size + d ≤ (palette 1 ((d+1)*(k+1)+1)).size := by omega
    have present := (rep.1 0).mpr (mem_range.mpr (by omega))
    have missing : 0 ∉ palette 1 ((d+1)*(k+1)+1) := by rw [dst.1]; simp
    have colors : range ((d+1)*k+1) ∪ Ico 1 ((d+1)*(k+1)+1) = range ((d+1)*(k+1)+1) := by
      ext i
      simp only [mem_union,mem_range,mem_Ico]
      omega
    simp only [trace, moves, ite_eq_left (And.intro bigger (And.intro present missing))]
    refine ⟨colors ▸ (merge_spec rep dst).1, ?_, trivial⟩
    calc
      _ = 2*(trace d k).items + 2*((d+1)*(k+1)) := by rw [Nat.mul_add]; omega
      _ = _ := by rw [items]; ring

#guard (trace 0 10).items == 56 && (trace 0 10).moves == 10
#guard (trace 1 10).items == 111 && (trace 1 10).moves == 10

/-- Along the path of one surviving color, record set size, cumulative
input size and successful moves across a size gap of at least d. A step can
also include any growth before the next move. -/
inductive Path (d : ℕ) : ℕ → ℕ → ℕ → Prop
  | start {s n : ℕ} (hs : 0 < s) (hn : s ≤ n) : Path d s n 0
  | step {s n k b t m : ℕ} (before : Path d s n k) (larger : s + d ≤ b)
      (fresh : b < t) (disjoint : n + b ≤ m) : Path d t m (k+1)

theorem minimum {d s n k : ℕ} (h : Path d s n k) : (d+1)*k+1 ≤ s ∧ (d+1)*k*(k+1)+2 ≤ 2*n := by
  induction h with
  | start hs hn => simp; omega
  | @step s n k b t m _ larger fresh disjoint ih =>
    have inc : (d+1)*(k+1) = (d+1)*k + d + 1 := by ring
    have sum : (d+1)*(k+1)*(k+1+1) = (d+1)*k*(k+1) + 2*((d+1)*(k+1)) := by ring
    omega

theorem attained (d k : ℕ) :
    Path d (trace d k).colors.size (trace d k).items (trace d k).moves := by
  rw [(trace_spec d k).1.2, card_range, (trace_spec d k).2.2]
  induction k with
  | zero => exact .start (by simp) (by simp [trace])
  | succ k ih =>
    have inc : (d+1)*(k+1) = (d+1)*k + d + 1 := by ring
    apply Path.step (b := (d+1)*(k+1)) ih (by omega) (by omega)
    simp only [trace, (palette_spec 1 ((d+1)*(k+1)+1)).2, Nat.card_Ico]
    omega

end ColorTransfers
