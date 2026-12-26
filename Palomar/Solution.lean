module
public import AlgorithmAnalysis.Profile

/-! # Joint cost bounds and local certificates -/

@[expose] public section
open Finset AlgorithmAnalysis AlgorithmAnalysis.Profile

namespace CostChallenge
section Orders
variable {P : Type} [PartialOrder P]

theorem exposure (U : Finset P) {k : ℕ} (F : Fin k → P → ℕ) (m : ∀ i, Monotone (F i)) :
    Adequate U F ↔ ∀ x ∈ U, ∃ i, Exposes U (F i) x := by
  exact adequate_iff m

theorem width (U : Finset P) (k : ℕ) : Supports U Monotone k ↔ WidthLE U k := by
  exact monotone_probes U k

theorem fixed [DecidableLE P] (A : Finset P) (k : ℕ) :
    (∃ F : Fin k → P → ℕ, (∀ i, Monotone (F i)) ∧
      ∀ B, Tests F A B ↔ Covered A B) ↔ (prune A).card ≤ k := by
  exact fixed_probes A k

end Orders

section Prices
variable {I : Type} [Fintype I]

/-- A continuation can inspect the result and return any finite set of extra costs. -/
theorem contexts {α : Type} (A B : Results I α) :
    (∀ x ∈ A, ∃ y ∈ B, x.value = y.value ∧ x.cost ≤ y.cost) ↔
    ∀ K : α → Finset (I → ℕ), ∀ t, observe A K t ≤ observe B K t := by
  exact contextual_raw

variable [DecidableEq I]

theorem linear (b : I → ℕ) (k : ℕ) :
    Supports (box b) LinearPrice k ↔
      ((∀ i, b i ≤ 1) ∧ (middle b).card ≤ k) ∨
      ∃ i, 2 ≤ b i ∧ (∀ j, j ≠ i → b j ≤ 1) ∧ 2 ^ (bits b).card ≤ k := by
  rw [linear_box,box_width]

theorem capped (b : I → ℕ) (k : ℕ) :
    Supports (box b) SingleCap k ↔
      (∏ i, (b i + 1)) ≤ k + (∑ i, (b i - 1)) + (if b = 0 then 0 else 1) := by
  rw [single_count,← targets_card]
  omega

/-- The competitor need not be separable. Its value at zero is retained. -/
theorem least (b : I → ℕ) (l : List (I → ℕ))
    (chain : l.Pairwise (· ≤ ·)) (fit : ∀ t ∈ l, t ≤ b) :
    let p := fee (rates b l)
    Monotone p ∧ Diminishing p ∧ (∀ t ∈ l, ∀ y, p t ≤ p y → t ≤ y) ∧
    ∀ f, Monotone f → Diminishing f → (∀ t ∈ l, Exposes (box b) f t) →
      ∀ y, f 0 + p y ≤ f y := by
  refine ⟨fee_mono _,(rates_falling b l).diminishing,?_,?_⟩
  · intro t ht y le
    rw [rates_clip fit y] at le
    exact (rates_expose chain fit t ht _ (mem_box.mpr inf_le_right) le).trans inf_le_left
  · intro f m d ok y
    rw [rates_clip fit y]
    exact (fee_minimum chain fit m d ok _ inf_le_right).trans (m inf_le_left)

theorem magnitude (b : I → ℕ) (l : List (I → ℕ))
    (chain : l.Pairwise (· ≤ ·)) (fit : ∀ t ∈ l, t ≤ b) :
    let p := fee (rates b l)
    p b + 1 ≤ digits 0 l ∧ digits 0 l ≤ 2 ^ total b ∧
    ((∀ i, b i ≤ 1) → p b + 1 = digits 0 l) ∧
    (p b + 1 = 2 ^ total b ↔ (∀ i, b i ≤ 1) ∧ UnitSteps 0 b l) := by
  have low : ∀ t ∈ l, (0 : I → ℕ) ≤ t := fun _ _ _ => Nat.zero_le _
  refine ⟨?_,?_,?_,fee_bits_eq_iff chain fit⟩
  · simpa [fee] using rates_digits chain fit low
  · simpa [total] using digits_le chain fit low
  · intro h
    simpa [fee] using bits_digits chain fit low h

theorem prices (b : I → ℕ) (k : ℕ) :
    Supports (box b) (fun f => Monotone f ∧ Diminishing f) k ↔ (middle b).card ≤ k := by
  exact diminishing_count b k

theorem limited (b : I → ℕ) (r k : ℕ) : Supports (box b) (Limited b r) k ↔ Fits b r k := by
  exact limited_iff b r k

theorem extremes (b : I → ℕ) (r k : ℕ) :
    ((∃ j, Supports (box b) (Limited b r) j) ↔ total b ≤ r) ∧
    (Supports (box b) (Limited b (2^total b - 1)) k ↔ (middle b).card ≤ k) := by
  exact ⟨ceiling_iff b r,limited_width b k⟩

theorem tradeoff (b : I → ℕ) (r k : ℕ) (small : ∀ i, b i ≤ 1)
    (h : Supports (box b) (Limited b r) k) :
    2 ^ total b ≤ 1 + k * Nat.log 2 (r+1) ∧
    (k = (middle b).card → (total b / 2 + 1) * (total b - total b / 2 + 1) ≤ r + 1) := by
  exact ⟨count_range small h,by rintro rfl; exact width_range small h⟩

theorem saturation (b : I → ℕ) :
    (∀ f, Saturated b f → Diminishing f → f 0 + (∏ i, (b i + 1)) ≤ f b + 1) ∧
    ∀ axes : List I, (∀ i, b i ≠ 0 → i ∈ axes) →
      let p := price (Saturated.positional b axes)
      Saturated b p ∧ Diminishing p ∧ p b + 1 = ∏ i, (b i + 1) := by
  refine ⟨fun _ sat d => sat.lower d,?_⟩
  intro axes cover
  obtain ⟨sat,eq⟩ := Saturated.positional_spec axes cover
  exact ⟨sat,Saturated.linear_dr _,eq⟩

theorem rigidity (b : I → ℕ) (f : (I → ℕ) → ℕ) (sat : Saturated b f) (d : Diminishing f) :
    (f 0 + (∏ i, (b i + 1)) = f b + 1 → Set.InjOn f (box b)) ∧
    (f 0 + (∏ i, (b i + 1)) = f b + 1 ↔
      ∃ axes, axes.Nodup ∧ (∀ j, j ∈ axes ↔ 0 < b j) ∧
        ∀ x ≤ b, f x = f 0 + price (Saturated.positional b axes) x) := by
  exact ⟨sat.inj d,sat.optimal d⟩

end Prices

section Executions
open AlgorithmAnalysis.Profile.System
variable {S I : Type}

theorem ranked (M : AlgorithmAnalysis.Profile.System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r ∧
      ∀ s, ∀ v ∈ F s, M.Run s (r s v) v ∧ ∀ k, M.Run s k v → r s v ≤ k := by
  exact ⟨fun h => h.ranked,fun ⟨_,c,_⟩ => c.exact⟩

theorem shortRanks [Fintype S] (M : AlgorithmAnalysis.Profile.System S I) (F : Table S I) :
    M.Exact F ↔ ∃ r, M.Certificate F r ∧ ∀ s, ∀ v ∈ F s, r s v < Fintype.card S := by
  exact exact_bounded_iff M F

/-- Horizon k includes all successful runs with fewer than k transitions. -/
theorem horizons [Fintype I] {n : ℕ} (N : Network n I) :
    let M := N.system
    ∃ F G, M.Through n F ∧ M.Through (n+1) G ∧ ∀ s,
      ((∀ t, M.Reaches s t → F t = G t) ↔ ∀ i, ¬ M.Unbounded s i) ∧
      (∀ J : I → Prop, (∀ t, M.Reaches s t → ∀ v ∈ G t, ∃ w ∈ F t, ∀ i, J i → v i ≤ w i) ↔
        ∀ i, J i → ¬ M.Unbounded s i) ∧
      ∀ i, (M.Pump s i ↔ M.Unbounded s i) ∧
        ((∀ t, M.Reaches s t → score (· i) (G t) ≤ score (· i) (F t)) ↔ ¬ M.Unbounded s i) := by
  refine ⟨_,_,N.through n,N.through (n+1),fun s => ⟨N.stable_all s,?_,
    fun i => ⟨N.pump_iff s i,N.stable_one s i⟩⟩⟩
  intro J
  simp_rw [← N.pump_iff]
  exact N.stable_on s J

end Executions
end CostChallenge
