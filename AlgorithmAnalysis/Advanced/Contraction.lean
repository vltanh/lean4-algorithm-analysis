module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Log

/-! Contraction without relabeling edges. Every original edge has a
distinct index, even parallel edges. A map on vertices represents the
current partition. Filtering edges at each stage drops loops. -/

@[expose] public section
namespace AlgorithmAnalysis.Contraction
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (u v : E → V)

def blocks (p : V → V) := univ.image p
def live {α : Type} [DecidableEq α] (p : V → α) := univ.filter fun e => p (u e) ≠ p (v e)
def merge (p : V → V) (e : E) (x : V) := if p x = p (u e) then p (v e) else p x

theorem contains (p : V → V) (x : V) : p x ∈ blocks p :=
  mem_image_of_mem p (mem_univ x)

theorem shrink (p : V → V) (e : E) (he : e ∈ live u v p) :
    (blocks (merge u v p e)).card + 1 = (blocks p).card := by
  have ne := (mem_filter.mp he).2
  have eq : blocks (merge u v p e) = (blocks p).erase (p (u e)) := by
    ext a
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      unfold merge
      split
      · exact mem_erase.mpr ⟨Ne.symm ne,contains p _⟩
      · exact mem_erase.mpr ⟨by assumption,contains p _⟩
    · intro h
      obtain ⟨neq,h⟩ := mem_erase.mp h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x,mem_univ _,by simp [merge,neq]⟩
  rw [eq,card_erase_add_one (contains p _)]

def Refines (p : V → V) (c : V → Bool) := ∀ x y, p x = p y → c x = c y

omit [Fintype V] [Fintype E] in
theorem safe {p : V → V} {c : V → Bool} (h : Refines p c)
    (e : E) (he : c (u e) = c (v e)) : Refines (merge u v p e) c := by
  intro x y eq
  unfold merge at eq
  unfold Refines at h
  split at eq <;> split at eq <;> grind

def nontrivial (c : V → Bool) := ∃ x y, c x ≠ c y

def singletonSide (p : V → V) (i : V) (x : V) := decide (p x = i)

theorem degree_sum (p : V → V) :
    ∑ i ∈ blocks p, (live u v (singletonSide p i)).card = 2 * (live u v p).card := by
  simp only [live,card_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases eq : p (u e) = p (v e)
  · simp [singletonSide,eq]
  · have splitCost (i : V) : (if singletonSide p i (u e) ≠ singletonSide p i (v e)
          then 1 else 0 : ℕ) =
        (if p (u e) = i then 1 else 0) + (if p (v e) = i then 1 else 0) := by
      by_cases a : p (u e) = i
      · subst i; simp [singletonSide,Ne.symm eq]
      by_cases b : p (v e) = i
      · subst i; simp [singletonSide,eq]
      simp [singletonSide,a,b]
    simp only [splitCost,sum_add_distrib]
    simp [eq,contains]

omit [Fintype V] in
theorem crossing {p : V → V} {c : V → Bool} (h : Refines p c) :
    live u v c ⊆ live u v p := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,fun eq => (mem_filter.mp he).2 (h _ _ eq)⟩

theorem edges {p : V → V} {c : V → Bool} (h : Refines p c) (nc : nontrivial c)
    (opt : ∀ b, nontrivial b → (live u v c).card ≤ (live u v b).card) :
    (blocks p).card * (live u v c).card ≤ 2 * (live u v p).card := by
  rw [← degree_sum,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => opt _ ?_
  obtain ⟨z,_,rfl⟩ := mem_image.mp hi
  obtain ⟨x,y,ne⟩ := nc
  by_cases e : p x = p z
  · have a : p y ≠ p z := fun f => ne (h _ _ (e.trans f.symm))
    exact ⟨z,y,by simp [singletonSide,a]⟩
  · exact ⟨z,x,by simp [singletonSide,e]⟩

/-- Probability of never selecting an edge of the marked cut in d steps.
Each summand uses a fresh uniform edge of the current multigraph. -/
def survival (c : V → Bool) : ℕ → (V → V) → ℚ
  | 0, _ => 1
  | d+1, p => (∑ e ∈ live u v p, if c (u e) = c (v e)
      then survival c d (merge u v p e) else 0) / (live u v p).card


theorem karger (c : V → Bool) (nc : nontrivial c) (pos : 0 < (live u v c).card)
    (opt : ∀ b, nontrivial b → (live u v c).card ≤ (live u v b).card)
    (d : ℕ) (p : V → V) (h : Refines p c) (size : (blocks p).card = d+2) :
    2 / (((d : ℚ)+2)*(d+1)) ≤ survival u v c d p := by
  induction d generalizing p with
  | zero => norm_num [survival]
  | succ d ih =>
    classical
    let good := live u v p \ live u v c
    have sub := crossing u v h
    have count : good.card + (live u v c).card = (live u v p).card :=
      card_sdiff_add_card_eq_card sub
    have deg := edges u v h nc opt
    rw [size] at deg
    have ep : (0 : ℚ) < (live u v p).card := by
      exact_mod_cast pos.trans_le (card_le_card sub)
    have ratio : ((d : ℚ)+1) * (live u v p).card ≤ (d+3) * good.card := by
      have nat : (d+1) * (live u v p).card ≤ (d+3) * good.card := by
        nlinarith
      exact_mod_cast nat
    have eq : {e ∈ live u v p | c (u e) = c (v e)} = good := by
      ext; simp [good,live]
    rw [survival,← sum_filter,eq, le_div_iff₀ ep]
    refine le_trans (b := ∑ _e ∈ good, (2 : ℚ) / (((d : ℚ)+2)*(d+1))) ?_ ?_
    · rw [sum_const,nsmul_eq_mul,Nat.cast_succ]
      field_simp
      nlinarith
    · refine sum_le_sum fun e he => ?_
      obtain ⟨a,b⟩ := mem_sdiff.mp he
      have eqc : c (u e) = c (v e) := by simpa [live] using b
      apply ih _ (safe u v h e eqc)
      have := shrink u v p e a
      omega

theorem initial (c : V → Bool) (nc : nontrivial c) (pos : 0 < (live u v c).card)
    (opt : ∀ b, nontrivial b → (live u v c).card ≤ (live u v b).card)
    (d : ℕ) (size : Fintype.card V = d+2) :
    2 / (((d : ℚ)+2)*(d+1)) ≤ survival u v c d id :=
  karger u v c nc pos opt d id (fun _ _ eq => congrArg c eq) (by simp [blocks,size])

end AlgorithmAnalysis.Contraction
