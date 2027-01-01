module
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Minimum isolating cuts from bit cuts. The output regions are disjoint
and retain a global optimum for every terminal. -/

@[expose] public section
namespace AlgorithmAnalysis.Isolation
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {k b : ℕ}

theorem codes (k : ℕ) : Nonempty (Fin k ↪ (Fin (Nat.clog 2 k) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using Nat.le_pow_clog (by decide : 1 < 2) k

def cut (u v : E → V) (w : E → ℕ) (s : Finset V) :=
  ∑ e, if (u e ∈ s ↔ v e ∈ s) then 0 else w e

omit [Fintype V] in
theorem submodular (u v : E → V) (w : E → ℕ) (a c : Finset V) :
    cut u v w (a ∩ c) + cut u v w (a ∪ c) ≤ cut u v w a + cut u v w c := by
  unfold cut
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases ua : u e ∈ a <;> by_cases va : v e ∈ a <;>
    by_cases uc : u e ∈ c <;> by_cases vc : v e ∈ c <;>
    simp [ua,va,uc,vc]

theorem symmetric (u v : E → V) (w : E → ℕ) (a : Finset V) :
    cut u v w aᶜ = cut u v w a := by
  unfold cut
  apply sum_congr rfl
  intro e _
  by_cases h : u e ∈ a <;> by_cases j : v e ∈ a <;> simp [h,j]

variable (t : Fin k → V) (f : Finset V → ℕ) (code : Fin k ↪ (Fin b → Bool))
  (sides : Fin b → Finset V)

def Isolates (i : Fin k) (s : Finset V) := ∀ j, t j ∈ s ↔ i = j

def region (i : Fin k) := univ.filter fun x : V =>
  ∀ h, x ∈ sides h ↔ code i h = true

theorem disjoint {i j : Fin k} (ne : i ≠ j) :
    Disjoint (region code sides i) (region code sides j) := by
  apply Finset.disjoint_left.mpr
  intro x a c
  apply ne
  apply code.injective
  funext h
  exact Bool.eq_iff_iff.mpr (((mem_filter.mp a).2 h).symm.trans ((mem_filter.mp c).2 h))

def Minimum (P : Finset V → Prop) (s : Finset V) :=
  P s ∧ ∀ a, P a → f s ≤ f a

def BitCuts := ∀ h, Minimum f (fun a => ∀ j, t j ∈ a ↔ code j h = true) (sides h)

theorem orient (sym : ∀ a, f aᶜ = f a) (bits : BitCuts t f code sides)
    (i : Fin k) (h : Fin b) :
    Minimum f (fun a => ∀ j, t j ∈ a ↔ code j h = code i h)
      (if code i h then sides h else (sides h)ᶜ) := by
  cases z : code i h with
  | true => exact bits h
  | false =>
    obtain ⟨p,m⟩ := bits h
    constructor
    · intro j
      simp [p j]
    · intro a ha
      have e := m aᶜ (by intro j; simp [ha j])
      simpa [sym] using e

theorem localize (sym : ∀ a, f aᶜ = f a)
    (sub : ∀ a c, f (a ∩ c) + f (a ∪ c) ≤ f a + f c)
    (bits : BitCuts t f code sides) (i : Fin k) (a : Finset V) (ok : Isolates t i a) :
    ∃ z, Isolates t i z ∧ z ⊆ region code sides i ∧ f z ≤ f a := by
  have shrink (hs : Finset (Fin b)) :
      ∃ z, Isolates t i z ∧ (∀ x ∈ z, ∀ h ∈ hs, x ∈ sides h ↔ code i h = true) ∧ f z ≤ f a := by
    induction hs using Finset.induction_on with
    | empty => exact ⟨a,ok,by simp,le_rfl⟩
    | @insert h hs _ ih =>
      obtain ⟨z,hz,prev,le⟩ := ih
      let c := if code i h then sides h else (sides h)ᶜ
      obtain ⟨p,m⟩ := orient t f code sides sym bits i h
      change ∀ j, t j ∈ c ↔ _ at p
      have keep : f c ≤ f (z ∪ c) := m _ (by
        intro j
        rw [mem_union,hz,p]
        exact or_iff_right_of_imp (fun e => by rw [e]))
      refine ⟨z ∩ c,?_,?_,by have := sub z c; omega⟩
      · intro j
        rw [mem_inter,hz,p]
        exact and_iff_left_of_imp (fun e => by rw [e])
      · intro x hx j hj
        obtain ⟨a1,a2⟩ := mem_inter.mp hx
        rcases mem_insert.mp hj with rfl|r
        · unfold c at a2
          cases q : code i j <;> simp [q] at a2 ⊢ <;> exact a2
        · exact prev _ a1 _ r
  obtain ⟨z,hz,h,le⟩ := shrink univ
  exact ⟨z,hz,fun x hx => mem_filter.mpr ⟨mem_univ _,fun i => h x hx i (mem_univ _)⟩,le⟩

theorem optimal (sym : ∀ a, f aᶜ = f a)
    (sub : ∀ a c, f (a ∩ c) + f (a ∪ c) ≤ f a + f c)
    (bits : BitCuts t f code sides) (i : Fin k) (z : Finset V)
    (restricted : Minimum f (fun a => Isolates t i a ∧ a ⊆ region code sides i) z) :
    Minimum f (Isolates t i) z := by
  refine ⟨restricted.1.1,?_⟩
  intro a ha
  obtain ⟨c,h,e,l⟩ := localize t f code sides sym sub bits i a ha
  exact (restricted.2 c ⟨h,e⟩).trans l


/-- The disjoint union of k restricted instances has one source side
per copy. Its capacity is the sum of the capacities in the copies.
Replacing just one side preserves all other terminal constraints. -/
def Allowed (z : Fin k → Finset V) := ∀ i,
  Isolates t i (z i) ∧ z i ⊆ region code sides i

theorem batch (sym : ∀ a, f aᶜ = f a)
    (sub : ∀ a c, f (a ∩ c) + f (a ∪ c) ≤ f a + f c)
    (bits : BitCuts t f code sides) (z : Fin k → Finset V)
    (ok : Allowed t code sides z)
    (best : ∀ y, Allowed t code sides y → (∑ i, f (z i)) ≤ ∑ i, f (y i)) :
    ∀ i, Minimum f (Isolates t i) (z i) := by
  intro i
  apply optimal t f code sides sym sub bits
  refine ⟨ok i,?_⟩
  intro a good
  let y := Function.update z i a
  have fits : Allowed t code sides y := by
    intro j
    by_cases h : j = i
    · subst j
      simpa [y] using good
    · simpa [y,h] using ok j
  have e := best y fits
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _
    (fun j => f (y j)) (mem_univ i)] at e
  have eq : ∑ j ∈ univ.erase i, f (y j) = ∑ j ∈ univ.erase i, f (z j) := by
    exact sum_congr rfl fun j hj => by rw [show y j = z j from Function.update_of_ne (ne_of_mem_erase hj) _ _]
  rw [eq] at e
  simpa [y] using e


inductive CutQuery

/-- The first oracle serves terminal bipartitions. The second solves
one disjoint union of restricted minimum cut instances. -/
def separate (split : Fin b → Finset V)
    (joint : (Fin k → Finset V) → Fin k → Finset V) :=
  (Measured.materialize CutQuery split).bind fun s =>
    Measured.tick CutQuery (joint (region code s))

theorem calls (sym : ∀ a, f aᶜ = f a)
    (sub : ∀ a c, f (a ∩ c) + f (a ∪ c) ≤ f a + f c)
    (bits : BitCuts t f code sides)
    (joint : (Fin k → Finset V) → Fin k → Finset V)
    (joint_spec : ∀ s, BitCuts t f code s →
      let z := joint (region code s)
      Allowed t code s z ∧ ∀ y, Allowed t code s y → (∑ i, f (z i)) ≤ ∑ i, f (y i)) :
    let r := separate code sides joint
    r.cost = b+1 ∧ ∀ i, Minimum f (Isolates t i) (r.value i) := by
  have eq : cache sides = sides := funext (cache_at sides)
  simp only [separate,Measured.materialize_exact,Measured.bind,Measured.tick,eq]
  obtain ⟨ok,best⟩ := joint_spec sides bits
  exact ⟨trivial,batch t f code sides sym sub bits _ ok best⟩

end AlgorithmAnalysis.Isolation
