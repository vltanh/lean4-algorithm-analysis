module
public import AlgorithmAnalysis.DataStructures.Fenwick
import Mathlib.Tactic.Ring

/-!
# Selection and range sums after interleaved range additions
Selection descends from the largest blocks and carries the running prefix.
The range structure stores differences and their first moments separately.
-/

@[expose] public section
namespace AlgorithmAnalysis.Fenwick
open Measured Finset RangeSums RankCarry

/-- The zero-based cell holding unit k, or the length if there are too few
units. The second component is the mass strictly before the returned cell. -/
def select (k : ℤ) : Tree → Measured Read (ℕ × ℤ)
  | .empty => .pure (0,0)
  | .level a t =>
    (select k t).bind fun (j,s) =>
      if j < a.size then
        let v := s + readArray a j
        tick Read (if v < k then (2*j+1,v) else (2*j,s))
      else .pure (2*j,s)

variable {t : Tree} {n : ℕ} {x : ℕ → ℤ}

/-- The local crossing implies the usual order statistic for nonnegative
weights. The descent itself needs no assumption on the signs. -/
theorem Represents.select_crossing (ok : Represents t n x) (k : ℤ) (pos : 0 < k) :
    let r := select k t
    let j := r.value.1
    let s := r.value.2
    j ≤ n ∧ s = ∑ i ∈ range j, x i ∧ s < k ∧
      (j < n → k ≤ s + x j) ∧ r.cost ≤ bits n ∧
      (j = 0 → r.cost = bits n) := by
  induction ok with
  | empty => simp [select, Measured.pure, pos, bits]
  | @level n a t x hp hs ha _ ih =>
    generalize hr : select k t = r at *
    obtain ⟨⟨j,s⟩,c⟩ := r
    obtain ⟨hj,eq,lt,bnd,le,z⟩ := ih
    dsimp only at *
    rw [sum_pairs] at eq
    unfold pairs at bnd
    rw [select, hr, bits_step hp]
    dsimp only [Measured.bind]
    by_cases hj' : j < a.size
    · rw [ite_eq_left hj']
      simp only [readArray, ha j (by omega), Option.getD_some, tick]
      split
      · simp only [sum_range_succ]
        exact ⟨by omega, by rw [eq], by omega, fun h => by have := bnd (by omega); omega,
          by omega, by omega⟩
      · exact ⟨by omega, eq, lt, by dsimp only; omega, by omega, by omega⟩
    · rw [ite_eq_right hj']
      dsimp only [Measured.pure]
      exact ⟨by omega,eq,lt,by omega,by omega,by omega⟩

theorem Represents.select_spec (ok : Represents t n x) (nn : ∀ i < n, 0 ≤ x i)
    {k : ℤ} (pos : 0 < k) :
    let r := select k t
    r.value.1 ≤ n ∧ (∀ j ≤ n, (∑ i ∈ range j, x i) < k ↔ j ≤ r.value.1) ∧
      r.cost ≤ bits n := by
  obtain ⟨size,eq,lt,next,le,_⟩ := ok.select_crossing k pos
  have mono : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (∑ a ∈ range i, x a) ≤ ∑ a ∈ range j, x a := by
    intro i j h hn
    induction j with
    | zero => simp [show i = 0 by omega]
    | succ j ih =>
      rcases h.eq_or_lt with h|h
      · exact h ▸ le_rfl
      rw [sum_range_succ]
      have := ih (by omega) (by omega)
      have := nn j (by omega)
      omega
  refine ⟨size, fun j hj => ⟨fun h => ?_, fun h => ?_⟩, le⟩
  · by_contra! bad
    have v := mono ((select k t).value.1+1) j bad hj
    rw [sum_range_succ, ← eq] at v
    have := next (by omega)
    omega
  · exact (mono j _ h size).trans_lt (eq ▸ lt)

theorem Represents.select_sharp (ok : Represents t n x) (nn : ∀ i < n, 0 ≤ x i)
    {k : ℤ} (pos : 0 < k) (first : k ≤ x 0) :
    (select k t).cost = bits n := by
  apply (ok.select_crossing k pos).2.2.2.2.2
  have ⟨le,spec,_⟩ := ok.select_spec nn pos
  by_contra! h
  have := (spec 1 (by omega)).mpr (by omega)
  simp at this
  omega

namespace Dual

abbrev State := Tree × Tree
def moment (d : ℕ → ℤ) (j : ℕ) := (j : ℤ) * d j

def Valid (s : State) (n : ℕ) (x : ℕ → ℤ) :=
  ∃ d, Represents s.1 (n+1) d ∧ Represents s.2 (n+1) (moment d) ∧ Effects d n x

def zero (n : ℕ) : Measured Addition State :=
  (start n).map fun a => (a,a)

theorem zero_spec (n : ℕ) :
    Valid (zero n).value n (fun _ => 0) ∧ (zero n).cost = n+1-pop (n+1) := by
  obtain ⟨sz,e⟩ := empty_spec n
  have ⟨a,b⟩ := build_spec (RangeSums.empty n)
  rw [sz] at a b
  refine ⟨⟨_,a,a.congr ?_,e⟩,b⟩
  intro j hj
  simp [readArray,RangeSums.empty,hj,moment]

def update (s : State) (l r : ℕ) (v : ℤ) : Measured Write State :=
  (rangeAdd s.1 l r v).bind fun a =>
    (add s.2 l (l*v)).bind fun b =>
      (add b r (r * (-v))).map fun c => (a,c)

private theorem change (d : ℕ → ℤ) (i : ℕ) (v : ℤ) :
    bump (moment d) i (i*v) = moment (bump d i v) := by
  funext j
  by_cases h : i = j
  · subst i; simp [bump,moment,mul_add]
  · simp [bump,moment,h]

variable {s : State}
theorem Valid.update_spec (ok : Valid s n x) {l r : ℕ} (hl : l ≤ r) (v : ℤ) :
    Valid (update s l r v).value n (increase x l r v) ∧
    (update s l r v).cost ≤ 4 * bits (n+1) := by
  obtain ⟨d,a,b,e⟩ := ok
  obtain ⟨a₁,u,_⟩ := a.add_spec l v
  obtain ⟨a₂,w,_⟩ := a₁.add_spec r (-v)
  obtain ⟨b₁,p,_⟩ := b.add_spec l (l*v)
  obtain ⟨b₂,q,_⟩ := b₁.add_spec r (r * (-v))
  rw [change,change] at b₂
  simp only [update,rangeAdd,Measured.bind,Measured.map]
  exact ⟨⟨_,a₂,b₂,e.update hl v⟩,by omega⟩

def rangePrefix (s : State) (k : ℕ) : Measured Read ℤ :=
  (prefixSum s.1 k).bind fun a => (prefixSum s.2 k).map fun b => k * a - b

theorem Valid.prefix_spec (ok : Valid s n x) {k : ℕ} (hk : k ≤ n) :
    (rangePrefix s k).value = ∑ i ∈ range k, x i ∧ (rangePrefix s k).cost = 2 * pop k := by
  obtain ⟨d,a,b,e⟩ := ok
  obtain ⟨u,cu,bu⟩ := a.prefix_spec (show k ≤ n+1 by omega)
  obtain ⟨v,cv,bv⟩ := b.prefix_spec (show k ≤ n+1 by omega)
  simp only [rangePrefix,Measured.bind,Measured.map,u,v,cu,cv,two_mul,and_true]
  clear u v cu cv bu bv
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ x, ← ih (by omega), ← e k (by omega), sum_range_succ,
        sum_range_succ, moment, Nat.cast_succ]
    ring

def sumRange (s : State) (l r : ℕ) : Measured Read ℤ :=
  (rangePrefix s r).bind fun a => (rangePrefix s l).map (a - ·)

theorem Valid.sum_spec (ok : Valid s n x) {l r : ℕ} (hl : l ≤ r) (hr : r ≤ n) :
    (sumRange s l r).value = ∑ i ∈ Ico l r, x i ∧
    (sumRange s l r).cost = 2 * (pop l + pop r) := by
  obtain ⟨a,b⟩ := ok.prefix_spec hr
  obtain ⟨c,d⟩ := ok.prefix_spec (hl.trans hr)
  simp only [sumRange,Measured.bind,Measured.map,a,b,c,d,sum_Ico_eq_sub _ hl]
  exact ⟨trivial, by omega⟩

end Dual
end AlgorithmAnalysis.Fenwick
