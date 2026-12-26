module
public import AlgorithmAnalysis.Profile.Tests.Box

/-! # Sharp budgets for capped additive probes on a finite box -/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def SingleCap (f : (I → ℕ) → ℕ) := ∃ t, f = cap t
def support (x : I → ℕ) := univ.filter fun i => 0 < x i

def targets (b : I → ℕ) : Finset (I → ℕ) :=
  (box b).filter fun x => (2 ≤ (support x).card) ∨
    (∀ i, 0 < x i → x i = b i) ∧ ((support x).Nonempty ∨ b = 0)

namespace Single

variable {x t b : I → ℕ}

omit [DecidableEq I] in
theorem below (h : x ≤ t) : cap t x = total x :=
  sum_congr rfl fun i _ => min_eq_right (h i)

theorem exchange (h : x ≤ b) (xt : x ≤ t) (e : Exposes (box b) (cap t) x)
    (i j : I) (ne : i ≠ j) (pos : 0 < x i) (slack : x j < b j) : t j ≤ x j := by
  by_contra! gain
  let y := Function.update x i (x i - 1)
  have split : y + Pi.single i 1 = x := by
    ext k
    by_cases eq : k = i
    · subst k
      simp [y, Nat.sub_add_cancel pos]
    · simp [y, eq]
  have move (u : I → ℕ) (fit : x ≤ u) (free : x j < u j) : y + Pi.single j 1 ≤ u := by
    intro k
    have le : x k ≤ u k := fit k
    by_cases kj : k = j
    · subst k
      simpa [y, ne.symm] using free
    by_cases ki : k = i
    · subst k
      simp [y, kj]
      omega
    · simpa [y, kj, ki] using le
  have increment (u : I) : total (y + Pi.single u 1) = total y + 1 := by
    simpa [price, total] using price_single (fun _ => 1) y u
  have tie : cap t x = cap t (y + Pi.single j 1) := by
    rw [below xt, below (move t xt gain), increment, ← split, increment]
  have fail : x i ≤ (y + Pi.single j 1 : I → ℕ) i :=
    e _ (mem_box.mpr (move b h slack)) tie.le i
  simp [ne, y] at fail
  omega

end Single

/-- A cap exposes a point exactly when it covers the point and every feasible
unit transfer between distinct coordinates reduces the score. -/
theorem cap_point (b x t : I → ℕ) (h : x ≤ b) :
    Exposes (box b) (cap t) x ↔ x ≤ t ∧
      (∀ i j, i ≠ j → 0 < x i → x j < b j → t j ≤ x j) := by
  constructor
  · intro e
    let y := fun i => min (t i) (x i)
    have hy : y ≤ b := fun i => (min_le_right _ _).trans (h i)
    have tie : cap t x = cap t y := by
      simp [cap, y]
    have fit : x ≤ t := fun i => (e _ (mem_box.mpr hy) tie.le i).trans (min_le_left _ _)
    exact ⟨fit, Single.exchange h fit e⟩
  · rintro ⟨fit, closed⟩ y hy le i
    rw [mem_box] at hy
    by_contra! drop
    have pos : 0 < x i := Nat.zero_lt_of_lt drop
    apply le.not_gt
    apply sum_lt_sum
    · intro j _
      rw [min_eq_right (fit j)]
      by_cases ne : i = j
      · subst j
        exact (min_le_right _ _).trans drop.le
      by_cases slack : x j < b j
      · exact (min_le_left _ _).trans (closed i j ne pos slack)
      · exact (min_le_right _ _).trans ((hy j).trans (le_of_not_gt slack))
    · exact ⟨i, mem_univ _, (min_le_right _ _).trans_lt (drop.trans_eq (min_eq_right (fit i)).symm)⟩

/-- Any cap exposing a target has that target as its restriction to the box. -/
theorem cap_required (b t x : I → ℕ) (h : x ∈ targets b) (e : Exposes (box b) (cap t) x) :
    (fun i => min (t i) (b i)) = x := by
  obtain ⟨inside, kind⟩ := mem_filter.mp h
  have le := mem_box.mp inside
  obtain ⟨fit, closed⟩ := (cap_point b x t le).mp e
  ext j
  refine le_antisymm ?_ (le_min (fit j) (le j))
  by_cases slack : x j < b j
  case neg => exact (min_le_right _ _).trans (le_of_not_gt slack)
  apply (min_le_left _ _).trans
  have other (i) (hi : i ∈ support x) (ne : i ≠ j) : t j ≤ x j :=
    closed i j ne (mem_filter.mp hi).2 slack
  rcases kind with wide | ⟨full, some | zero⟩
  · obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp wide
    by_cases eq : u = j
    · subst j
      exact other v hv ne.symm
    · exact other u hu eq
  · obtain ⟨i, hi⟩ := some
    apply other i hi
    rintro rfl
    exact slack.ne (full _ (mem_filter.mp hi).2)
  · simp [zero] at slack

namespace Single

variable {x b : I → ℕ} {i : I}

omit [DecidableEq I] in
theorem pos_support (ne : x ≠ 0) : (support x).Nonempty := by
  by_contra absent
  apply ne
  ext i
  exact Nat.eq_zero_of_not_pos (fun pos => absent ⟨i, mem_filter.mpr ⟨mem_univ _, pos⟩⟩)

theorem top_target (b : I → ℕ) : b ∈ targets b := by
  refine mem_filter.mpr ⟨mem_box.mpr le_rfl, .inr ⟨fun _ _ => rfl, ?_⟩⟩
  exact or_iff_not_imp_right.mpr pos_support

theorem axis {u : ℕ} (pos : 0 < u) : support (Pi.single i u) = {i} := by
  ext j
  by_cases eq : j = i <;> simp [support, eq, pos]

omit [Fintype I] in
theorem axis_le {u : ℕ} (h : u ≤ b i) : Pi.single i u ≤ b := by
  intro j
  by_cases eq : j = i
  · simpa [eq] using h
  · simp [eq]

theorem on_axis (hi : i ∈ support x) (small : (support x).card ≤ 1) :
    x = Pi.single i (x i) := by
  ext j
  by_cases eq : j = i
  · simp [eq]
  · rw [Pi.single_eq_of_ne eq]
    exact Nat.eq_zero_of_not_pos fun pos =>
      eq (card_le_one_iff.mp small (mem_filter.mpr ⟨mem_univ _, pos⟩) hi)

theorem axis_target (pos : 0 < b i) : Pi.single i (b i) ∈ targets b := by
  have s : support (Pi.single i (b i)) = {i} := axis pos
  refine mem_filter.mpr ⟨mem_box.mpr (axis_le le_rfl), .inr ⟨?_, .inl (by simp [s])⟩⟩
  intro j hj
  have mem : j ∈ support (Pi.single i (b i)) := mem_filter.mpr ⟨mem_univ _, hj⟩
  rw [s, mem_singleton] at mem
  simp [mem]

end Single

open Single

/-- A target exposes itself. A point on an axis can use the endpoint
of that axis, and the origin can use any target. -/
theorem cap_suffices (b x : I → ℕ) (h : x ≤ b) :
    ∃ t ∈ targets b, Exposes (box b) (cap t) x := by
  by_cases zero : x = 0
  · subst x
    exact ⟨b, top_target b, fun _ _ _ i => Nat.zero_le _⟩
  by_cases wide : 2 ≤ (support x).card
  · refine ⟨x, mem_filter.mpr ⟨mem_box.mpr h, .inl wide⟩, ?_⟩
    exact (cap_point b x x h).mpr ⟨le_rfl, fun _ _ _ _ _ => le_rfl⟩
  obtain ⟨i, hi⟩ := pos_support zero
  have small : (support x).card ≤ 1 := by omega
  have only (j) (pos : 0 < x j) : j = i :=
    card_le_one_iff.mp small (mem_filter.mpr ⟨mem_univ _, pos⟩) hi
  have p : 0 < b i := ((mem_filter.mp hi).2 : 0 < x i).trans_le (h i)
  refine ⟨Pi.single i (b i), axis_target p, (cap_point _ _ _ h).mpr ⟨?_, ?_⟩⟩
  · intro j
    by_cases pos : 0 < x j
    · simpa [only j pos] using h i
    · exact (le_of_not_gt pos).trans (Nat.zero_le _)
  · intro u j ne pos _
    rw [Pi.single_eq_of_ne (show j ≠ i from (only u pos) ▸ ne.symm)]
    exact Nat.zero_le _

/-- After clipping the cap parameters to the box, an adequate family
must contain each target. That inclusion also suffices. -/
theorem single_adequate (b : I → ℕ) {k : ℕ} (t : Fin k → I → ℕ) :
    Adequate (box b) (fun i => cap (t i)) ↔
    targets b ⊆ univ.image (fun i j => min (t i j) (b j)) := by
  rw [adequate_iff (fun i => cap_mono (t i))]
  constructor
  · intro all x hx
    obtain ⟨i, e⟩ := all x (mem_filter.mp hx).1
    exact mem_image.mpr ⟨i, mem_univ _, cap_required _ _ _ hx e⟩
  · intro sub x hx
    obtain ⟨u, mem, ex⟩ := cap_suffices b x (mem_box.mp hx)
    obtain ⟨i, _, eq⟩ := mem_image.mp (sub mem)
    have same (y) (hy : y ∈ box b) : cap u y = cap (t i) y := by
      rw [← eq]
      exact sum_congr rfl fun j _ => by
        change min (min (t i j) (b j)) (y j) = _
        rw [min_assoc, min_eq_right (mem_box.mp hy j)]
    refine ⟨i, fun y hy le => ex y hy ?_⟩
    rw [same x hx, same y hy]
    exact le

/-- Minimum adequate families have the same set of clipped cap vectors. -/
theorem single_unique (b : I → ℕ) {k : ℕ} (t : Fin k → I → ℕ)
    (ok : Adequate (box b) (fun i => cap (t i))) (minimal : k = (targets b).card) :
    univ.image (fun i j => min (t i j) (b j)) = targets b := by
  symm
  apply eq_of_subset_of_card_le ((single_adequate b t).mp ok)
  exact card_image_le.trans (by simp [minimal])

/-- The target set indexes a minimum adequate family of single caps. -/
theorem single_count (b : I → ℕ) (k : ℕ) :
    Supports (box b) SingleCap k ↔ (targets b).card ≤ k := by
  classical
  constructor
  · rintro ⟨F, caps, ok⟩
    choose t eq using caps
    rw [funext eq] at ok
    exact (card_le_card ((single_adequate b t).mp ok)).trans (card_image_le.trans (by simp))
  · intro enough
    have size : Fintype.card ↥(targets b) ≤ Fintype.card (Fin k) := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using enough
    obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le size
    have : Nonempty ↥(targets b) := ⟨b, top_target b⟩
    let decode := Function.invFun (index : ↥(targets b) → Fin k)
    refine ⟨fun i => cap (decode i).val, fun i => ⟨_, rfl⟩,
      (adequate_iff fun i => cap_mono _).mpr ?_⟩
    intro x hx
    obtain ⟨t, mem, ex⟩ := cap_suffices b x (mem_box.mp hx)
    let u : ↥(targets b) := ⟨t, mem⟩
    have recover : decode (index u) = u := Function.leftInverse_invFun index.injective u
    refine ⟨index u, ?_⟩
    rw [recover]
    exact ex

namespace Single

/-- Each omitted nonzero point has a unique axis and a value strictly
between zero and the endpoint of that axis. -/
theorem omitted (b : I → ℕ) :
    ((box b \ targets b).erase 0).card = ∑ i, (b i - 1) := by
  let A : Finset (Σ _ : I, ℕ) := univ.sigma fun i => range (b i - 1)
  have size : A.card = ∑ i, (b i - 1) := by simp [A, card_sigma]
  rw [← size, eq_comm]
  apply card_bij (fun p _ => Pi.single p.1 (p.2 + 1))
  · rintro ⟨i, u⟩ hu
    have lt : u < b i - 1 := mem_range.mp (mem_sigma.mp hu).2
    have pos := Nat.succ_pos u
    have inner : u + 1 < b i := by omega
    have notZero : (Pi.single i (u + 1) : I → ℕ) ≠ 0 := by
      intro e
      simpa using congrFun e i
    refine mem_erase.mpr ⟨notZero, mem_sdiff.mpr ⟨mem_box.mpr (axis_le inner.le), ?_⟩⟩
    intro mem
    rcases (mem_filter.mp mem).2 with wide | ⟨full, _⟩
    · change 2 ≤ (support (Pi.single i (u + 1))).card at wide
      simp [axis pos] at wide
    · apply inner.ne
      simpa using full i (by simp)
  · rintro ⟨i, u⟩ _ ⟨j, v⟩ _ e
    change (Pi.single i (u+1) : I → ℕ) = Pi.single j (v+1) at e
    rcases Pi.single_eq_single_iff.mp e with ⟨rfl, he⟩ | ⟨bad, _⟩
    · rw [Nat.succ.inj he]
    · omega
  · intro x hx
    obtain ⟨ne, omitted⟩ := mem_erase.mp hx
    obtain ⟨inside, miss⟩ := mem_sdiff.mp omitted
    obtain ⟨i, hi⟩ := pos_support ne
    have small : (support x).card ≤ 1 := by
      by_contra! wide
      exact miss (mem_filter.mpr ⟨inside, .inl wide⟩)
    have axisEq := on_axis hi small
    have pos : 0 < x i := (mem_filter.mp hi).2
    have inner : x i < b i := by
      apply lt_of_le_of_ne (mem_box.mp inside i)
      intro eq
      apply miss
      rw [axisEq, eq]
      exact axis_target (eq ▸ pos)
    refine ⟨⟨i, x i - 1⟩, mem_sigma.mpr ⟨mem_univ _, mem_range.mpr ?_⟩, ?_⟩
    · change x i - 1 < b i - 1
      omega
    · change Pi.single i (x i - 1 + 1) = x
      rw [Nat.sub_add_cancel pos, ← axisEq]

end Single

/-- Subtract the interior axis points and, in a nontrivial box, the origin. -/
theorem targets_card (b : I → ℕ) :
    (targets b).card + (∑ i, (b i - 1)) + (if b = 0 then 0 else 1)
      = ∏ i, (b i + 1) := by
  have whole : (box b).card = ∏ i, (b i + 1) := by simp [box, Fintype.card_piFinset]
  have sub : targets b ⊆ box b := filter_subset _ _
  have eq := card_sdiff_add_card_eq_card sub
  rw [whole] at eq
  have count := omitted b
  by_cases z : b = 0
  · have bottom : (0 : I → ℕ) ∈ targets b := by subst b; exact top_target _
    have keep : (0 : I → ℕ) ∉ box b \ targets b := fun h => (mem_sdiff.mp h).2 bottom
    rw [erase_eq_of_notMem keep] at count
    rw [ite_eq_left z]
    omega
  · have missing : (0 : I → ℕ) ∈ box b \ targets b := by
      simp [targets, support, z]
    have plus := card_erase_add_one missing
    rw [ite_eq_right z]
    omega

end AlgorithmAnalysis.Profile
