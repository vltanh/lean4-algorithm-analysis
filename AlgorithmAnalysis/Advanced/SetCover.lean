module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted set cover. Each greedy step picks a set minimizing price per
new element. The harmonic ratio is attained when ties are adversarial. -/

@[expose] public section
namespace AlgorithmAnalysis.SetCover
open Finset PivotMean

theorem harmonic_gain (a b : ℕ) : harmonic a ≤ harmonic (a+b) ∧
    (b : ℚ) ≤ (harmonic (a+b) - harmonic a) * (a+b : ℚ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,harmonic]
    have pos : 0 < ((↑(a+b : ℕ) : ℚ)+1) := by positivity
    have eq := div_mul_cancel₀ (1 : ℚ) (ne_of_gt pos)
    have nonneg : 0 < 1 / ((↑(a+b : ℕ) : ℚ)+1) := by positivity
    push_cast at *
    constructor <;> nlinarith [ih.1,ih.2]

theorem mono {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  simpa [Nat.add_sub_of_le h] using (harmonic_gain a (b-a)).1

theorem logarithmic (k : ℕ) : 1 + (k : ℚ)/2 ≤ harmonic (2^k) := by
  induction k with
  | zero => norm_num [harmonic]
  | succ k ih =>
    rw [pow_succ,mul_two]
    have e := (harmonic_gain (2^k) (2^k)).2
    have p : 0 < (2:ℚ)^k := by positivity
    push_cast at *
    have h : 1/2 ≤ harmonic (2^k+2^k) - harmonic (2^k) := by
      apply le_of_mul_le_mul_right _ p
      linarith
    linarith

variable {X : Type} [DecidableEq X]
abbrev Offer (X : Type) := Finset X × ℚ

def Covers (g : Finset (Offer X)) (u : Finset X) :=
  ∀ x ∈ u, ∃ t ∈ g, x ∈ t.1

def potential (g : Finset (Offer X)) (u : Finset X) : ℚ :=
  ∑ t ∈ g, t.2 * harmonic (t.1 ∩ u).card

inductive Greedy (f : Finset (Offer X)) : Finset X → ℚ → Prop
  | done : Greedy f ∅ 0
  | take {u : Finset X} {t : Offer X} {p c : ℚ}
      (available : t ∈ f) (fresh : 0 < (t.1 ∩ u).card)
      (nonneg : 0 ≤ p) (price : t.2 = p * (t.1 ∩ u).card)
      (best : ∀ s ∈ f, p * (s.1 ∩ u).card ≤ s.2)
      (tail : Greedy f (u \ t.1) c) : Greedy f u (t.2+c)

theorem drop (a b : ℕ) (p w : ℚ) (pos : 0 ≤ p) (best : p * (a+b : ℚ) ≤ w) :
    p * b + w * harmonic a ≤ w * harmonic (a+b) := by
  obtain ⟨h,e⟩ := harmonic_gain a b
  nlinarith [mul_le_mul_of_nonneg_left e pos,
    mul_le_mul_of_nonneg_right best (sub_nonneg.mpr h)]

theorem amortized {f g : Finset (Offer X)} {u : Finset X} {c : ℚ}
    (run : Greedy f u c) (sub : g ⊆ f) (ok : Covers g u) :
    c ≤ potential g u := by
  induction run with
  | done => simp [potential,harmonic]
  | @take u t p c avail fresh nonneg price best tail ih =>
    specialize ih fun x h => ok x (mem_sdiff.mp h).1
    let part := fun s : Offer X => (s.1 ∩ u) ∩ t.1
    have covered : t.1 ∩ u ⊆ g.biUnion part := by
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨s,hs,h⟩ := ok x b
      exact mem_biUnion.mpr ⟨s,hs,mem_inter.mpr ⟨mem_inter.mpr ⟨h,b⟩,a⟩⟩
    have le : ((t.1 ∩ u).card : ℚ) ≤ ∑ s ∈ g, ((part s).card : ℚ) := by
      exact_mod_cast (card_le_card covered).trans card_biUnion_le
    rw [price]
    refine (add_le_add (mul_le_mul_of_nonneg_left le nonneg) ih).trans ?_
    unfold potential
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have z := card_sdiff_add_card_inter (s.1 ∩ u) t.1
    rw [inter_sdiff_assoc] at z
    have b := best s (sub hs)
    rw [← z,Nat.cast_add] at b
    rw [← z]
    exact drop _ _ _ _ nonneg b

theorem ratio {f g : Finset (Offer X)} {u : Finset X} {c : ℚ} {d : ℕ}
    (run : Greedy f u c) (sub : g ⊆ f) (ok : Covers g u)
    (cost : ∀ s ∈ g, 0 ≤ s.2) (width : ∀ s ∈ g, s.1.card ≤ d) :
    c ≤ (∑ s ∈ g, s.2) * harmonic d := by
  rw [sum_mul]
  refine (amortized run sub ok).trans (sum_le_sum fun s hs => ?_)
  exact mul_le_mul_of_nonneg_left
    (mono ((card_le_card inter_subset_left).trans (width s hs))) (cost s hs)


/-- A universal set of price one competes with singletons of
prices 1, 1/2, ..., 1/n. Greedy can peel them off in reverse order. -/
def single (i : ℕ) : Offer ℕ := ({i},1/((i:ℚ)+1))
def family (n : ℕ) : Finset (Offer ℕ) :=
  insert (range n,1) ((range n).image single)

theorem peel (n r : ℕ) (hr : r ≤ n) : Greedy (family n) (range r) (harmonic r) := by
  induction r with
  | zero => simpa [harmonic] using Greedy.done (f := family n)
  | succ r ih =>
    have pos : (0:ℚ) < r+1 := by positivity
    have price := div_mul_cancel₀ 1 pos.ne'
    rw [harmonic,add_comm (harmonic r)]
    refine Greedy.take (t := single r) (p := 1/((r:ℚ)+1)) ?_ ?_ (by positivity) ?_ ?_ ?_
    · exact mem_insert_of_mem (mem_image.mpr ⟨r,mem_range.mpr hr,rfl⟩)
    · simp [single]
    · simp [single]
    · intro s hs
      rcases mem_insert.mp hs with e|e
      · subst s
        simpa [inter_eq_right.mpr (range_mono hr)] using price.le
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      by_cases h : i ∈ range (r+1)
      · simp only [single,singleton_inter_of_mem h,card_singleton,Nat.cast_one,mul_one]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have le : (i:ℚ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h)
        linarith
      · have empty : {i} ∩ range (r+1) = (∅ : Finset ℕ) := by ext; simp; grind
        simp only [single,empty,card_empty,Nat.cast_zero,mul_zero]
        positivity
    · have diff : range (r+1) \ {r} = range r := by ext; simp; omega
      simpa only [single,diff] using (show Greedy (family n) (range r) (harmonic r)
        from ih (by omega))

theorem tight (n : ℕ) :
    Greedy (family n) (range n) (harmonic n) ∧
    {(range n,1)} ⊆ family n ∧ Covers {(range n,1)} (range n) ∧
    (∑ s ∈ ({(range n,1)} : Finset (Offer ℕ)), s.2) = 1 := by
  refine ⟨peel n n le_rfl,?_,?_,?_⟩ <;> simp [family,Covers]

end AlgorithmAnalysis.SetCover
