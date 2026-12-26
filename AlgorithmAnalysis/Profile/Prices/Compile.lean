module
public import AlgorithmAnalysis.Profile.Prices.Minimum

/-!
# Compiling a finite box into scalar tests

A middle point identifies a symmetric chain. Decoding its ranks in order
gives the targets for a diminishing price. Outside the box each marginal
vanishes past its coordinate bound, so the right side of a comparison
may contain arbitrary competitors.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b : I → ℕ}

def schedule (b : I → ℕ) (l : List I) (y : I → ℕ) :=
  let c := chainCode l b y
  (List.range (total b - 2*c.2 + 1)).map fun k => chainPoint l b c.1 (c.2+k)

def probe (b : I → ℕ) (l : List I) (y : I → ℕ) := fee (rates b (schedule b l y))

def test (b : I → ℕ) (l : List I) (A B : Finset (I → ℕ)) :=
  decide (∀ y ∈ middle b, score (probe b l y) A ≤ score (probe b l y) B)

theorem schedule_strict (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ≤ b) :
    (schedule b l y).Pairwise (· < ·) := by
  have H := chainCode_spec l cover
  obtain ⟨lo, hi⟩ := H.valid y hy
  have point (i : ℕ) (mem : i ∈ List.range (total b - 2*(chainCode l b y).2 + 1)) := by
    have bound := List.mem_range.mp mem
    exact chainPoint_spec l cover hy ((chainCode l b y).2 + i) (by omega) (by omega)
  unfold schedule
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j mi mj lt
  obtain ⟨a, keyA, rankA⟩ := point i mi
  obtain ⟨c, keyC, rankC⟩ := point j mj
  have ne : ¬ chainPoint l b (chainCode l b y).1 ((chainCode l b y).2 + j) ≤
      chainPoint l b (chainCode l b y).1 ((chainCode l b y).2 + i) := by
    intro le
    have := total_mono le
    omega
  exact lt_of_le_not_ge ((H.chain _ a _ c (keyA.trans keyC.symm)).resolve_right ne) ne

theorem schedule_spec (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ≤ b) :
    (schedule b l y).Pairwise (· ≤ ·) ∧
    (∀ x, x ∈ schedule b l y ↔ x ≤ b ∧ (chainCode l b x).1 = (chainCode l b y).1) := by
  refine ⟨(schedule_strict l cover hy).imp (fun h => h.le), ?_⟩
  have H := chainCode_spec l cover
  obtain ⟨lo, hi⟩ := H.valid y hy
  intro x
  unfold schedule
  constructor
  · intro mem
    obtain ⟨i, mi, rfl⟩ := List.mem_map.mp mem
    have bound := List.mem_range.mp mi
    obtain ⟨a, key, _⟩ := chainPoint_spec l cover hy
      ((chainCode l b y).2 + i) (by omega) (by omega)
    exact ⟨a, key⟩
  · rintro ⟨hx, same⟩
    have eq := H.const x hx y hy same
    obtain ⟨loX, hiX⟩ := H.valid x hx
    refine List.mem_map.mpr ⟨total x - (chainCode l b y).2, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_of_le (by omega), ← same]
    exact chainPoint_inv l cover hx

theorem schedule_partition (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {x} (hx : x ≤ b) :
    ∃! y, y ∈ middle b ∧ x ∈ schedule b l y := by
  obtain ⟨y, ⟨hy, key⟩, unique⟩ := (chainCode_spec l cover).meets_middle hx
  have by' := mem_box.mp (mem_filter.mp hy).1
  refine ⟨y, ⟨hy, ((schedule_spec l cover by').2 x).mpr ⟨hx, key.symm⟩⟩, ?_⟩
  rintro z ⟨hz, mem⟩
  have bz := mem_box.mp (mem_filter.mp hz).1
  exact unique z ⟨hz, (((schedule_spec l cover bz).2 x).mp mem).2.symm⟩

theorem rates_zero_above {ts : List (I → ℕ)} (fit : ∀ t ∈ ts, t ≤ b)
    (i : I) (r : ℕ) (hi : b i ≤ r) : rates b ts i r = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have le := (fit t List.mem_cons_self i).trans hi
    rw [rates, impose, ite_eq_right (not_lt.mpr le)]
    exact ih fun t ht => fit t (List.mem_cons_of_mem _ ht)

theorem rates_clip {ts : List (I → ℕ)} (fit : ∀ t ∈ ts, t ≤ b)
    (z : I → ℕ) : fee (rates b ts) z = fee (rates b ts) (z ⊓ b) := by
  symm
  apply sum_congr rfl
  intro i _
  apply sum_subset (range_mono (show (z ⊓ b) i ≤ z i from min_le_left _ _))
  intro r hr absent
  apply rates_zero_above fit
  have lt := mem_range.mp hr
  have no : ¬r < min (z i) (b i) := fun h => absent (mem_range.mpr h)
  omega

theorem probe_spec (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ≤ b) :
    Monotone (probe b l y) ∧ Diminishing (probe b l y) ∧
    ∀ x ∈ schedule b l y, ∀ z, probe b l y x ≤ probe b l y z → x ≤ z := by
  refine ⟨fee_mono _, (rates_falling _ _).diminishing, ?_⟩
  obtain ⟨chain, mem⟩ := schedule_spec l cover hy
  have fit := fun t ht => ((mem t).mp ht).1
  intro x hx z le
  have onBox := rates_expose chain fit x hx
  have clip : probe b l y z = probe b l y (z ⊓ b) := rates_clip fit z
  rw [clip] at le
  exact (onBox _ (mem_box.mpr inf_le_right) le).trans inf_le_left

theorem test_spec (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l)
    (A B : Finset (I → ℕ)) (sub : A ⊆ box b) :
    test b l A B = true ↔ Covered A B := by
  rw [test, decide_eq_true_eq]
  constructor
  · intro passes x hx
    obtain ⟨y, ⟨hy, member⟩, _⟩ := schedule_partition l cover (mem_box.mp (sub hx))
    obtain ⟨z, hz, le⟩ := (score_le_iff _).mp (passes y hy) x hx
    have bound := mem_box.mp (mem_filter.mp hy).1
    exact ⟨z, hz, (probe_spec l cover bound).2.2 x member z le⟩
  · exact fun cov _ _ => cov.score_le _ (fee_mono _)

theorem probe_least (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ≤ b)
    (f : (I → ℕ) → ℕ) (m : Monotone f) (d : Diminishing f)
    (ok : ∀ x ∈ schedule b l y, Exposes (box b) f x) :
    ∀ x ≤ b, f 0 + probe b l y x ≤ f x := by
  obtain ⟨chain, mem⟩ := schedule_spec l cover hy
  exact fee_minimum chain (fun t ht => ((mem t).mp ht).1) m d ok

/-- The same lower bound holds at arbitrary arguments. The hypotheses
on exposure only involve competitors inside the box. -/
theorem probe_least_global (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ≤ b)
    (f : (I → ℕ) → ℕ) (m : Monotone f) (d : Diminishing f)
    (ok : ∀ x ∈ schedule b l y, Exposes (box b) f x) (z : I → ℕ) :
    f 0 + probe b l y z ≤ f z := by
  have mem := (schedule_spec l cover hy).2
  have clip : probe b l y z = probe b l y (z ⊓ b) :=
    rates_clip (fun x hx => ((mem x).mp hx).1) z
  rw [clip]
  exact (probe_least l cover hy f m d ok _ inf_le_right).trans (m inf_le_left)

/-- Each middle point is the unique maximizer of its own price on the
middle rank. Omitting its test leaves an explicit undetected comparison. -/
theorem probe_essential (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) {y} (hy : y ∈ middle b) :
    let others := (middle b).erase y
    ¬ Covered {y} others ∧
    ∀ z ∈ middle b, score (probe b l z) {y} ≤ score (probe b l z) others ↔ z ≠ y := by
  have miss : ¬ Covered {y} ((middle b).erase y) := by
    intro cov
    obtain ⟨z, hz, le⟩ := cov y (mem_singleton_self _)
    exact (mem_erase.mp hz).1 (middle_thin b y hy z (mem_erase.mp hz).2 le).symm
  refine ⟨miss, ?_⟩
  intro z hz
  have bz := mem_box.mp (mem_filter.mp hz).1
  have own := ((schedule_spec l cover bz).2 z).mpr ⟨bz, rfl⟩
  have expose := (probe_spec l cover bz).2.2 z own
  rw [score_le_iff]
  constructor
  · rintro ok rfl
    obtain ⟨v, hv, le⟩ := ok z (mem_singleton_self _)
    exact (mem_erase.mp hv).1 (middle_thin b z hz v (mem_erase.mp hv).2 (expose v le)).symm
  · intro ne x hx
    rw [mem_singleton.mp hx]
    refine ⟨z, mem_erase.mpr ⟨ne, hz⟩, ?_⟩
    exact le_of_not_ge fun le => ne (middle_thin b z hz y hy (expose y le))

/-- Even a family of arbitrary monotone prices needs at least as many
tests as the compiled family. Competitors on the right are unrestricted. -/
theorem test_budget (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) :
    IsLeast {k | ∃ F : Fin k → (I → ℕ) → ℕ, (∀ i, Monotone (F i)) ∧
      ∀ A ⊆ box b, ∀ B, Tests F A B ↔ Covered A B} (middle b).card := by
  let e := (middle b).equivFin
  constructor
  · refine ⟨fun i => probe b l (e.symm i), fun i => fee_mono _, ?_⟩
    intro A sub B
    rw [← test_spec l cover A B sub, test, decide_eq_true_eq]
    constructor
    · intro passes y hy
      simpa only [e.symm_apply_apply] using passes (e ⟨y, hy⟩)
    · exact fun passes i => passes _ (e.symm i).2
  · rintro k ⟨F, mono, complete⟩
    have h : Adequate (box b) F := fun A sub B _ => complete A sub B
    exact (box_width b k).mp (h.width mono)

end AlgorithmAnalysis.Profile
