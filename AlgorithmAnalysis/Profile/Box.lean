module
public import AlgorithmAnalysis.Profile.LinearPrices

/-!
# Symmetric chains in finite boxes of event counts

The construction of de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk
splits a chain times an interval into chains with complementary endpoint
ranks. The middle rank meets each chain exactly once.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def total (x : I → ℕ) := ∑ i, x i
def middle (b : I → ℕ) := (box b).filter fun x => total x = total b / 2

structure Symmetric (b : I → ℕ) (key : (I → ℕ) → List ℕ) (low : (I → ℕ) → ℕ) : Prop where
  valid : ∀ x ≤ b, low x ≤ total x ∧ total x + low x ≤ total b
  const : ∀ x ≤ b, ∀ y ≤ b, key x = key y → low x = low y
  chain : ∀ x ≤ b, ∀ y ≤ b, key x = key y → x ≤ y ∨ y ≤ x
  full : ∀ x ≤ b, ∀ z, low x ≤ z → z + low x ≤ total b →
    ∃ y ≤ b, key y = key x ∧ total y = z

variable {b x y : I → ℕ} {i : I}

omit [DecidableEq I] in
theorem total_mono : Monotone (total (I := I)) :=
  fun _ _ h => sum_le_sum (fun i _ => h i)

omit [DecidableEq I] in
theorem eq_of_total_eq (h : x ≤ y) (eq : total x = total y) : x = y := by
  have le : ∀ i ∈ (univ : Finset I), x i ≤ y i := fun i _ => h i
  exact funext fun i => (sum_eq_sum_iff_of_le le).mp eq i (mem_univ _)

namespace Box

def zeroAt (x : I → ℕ) (i : I) := Function.update x i 0

theorem total_zeroAt (x : I → ℕ) (i : I) : total (zeroAt x i) + x i = total x := by
  have eq : ∑ j ∈ univ.erase i, zeroAt x i j = ∑ j ∈ univ.erase i, x j := by
    apply sum_congr rfl
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 _ _
  unfold total
  rw [← sum_erase_add _ (zeroAt x i) (mem_univ i), ← sum_erase_add _ x (mem_univ i), eq]
  simp [zeroAt]

omit [Fintype I] in
theorem zeroAt_mono (i : I) (le : x ≤ y) : zeroAt x i ≤ zeroAt y i := by
  intro j
  by_cases h : j = i
  · simp [zeroAt, h]
  simpa [zeroAt, h] using le j

omit [Fintype I] in
theorem lift_le (le : zeroAt x i ≤ zeroAt y i) (hi : x i ≤ y i) : x ≤ y := by
  intro j
  by_cases h : j = i
  · exact h.symm ▸ hi
  simpa [zeroAt, h] using le j

omit [Fintype I] in
theorem restore (h : x ≤ zeroAt b i) (u : ℕ) :
    zeroAt (Function.update x i u) i = x := by
  have eq : x i = 0 := by simpa [zeroAt] using h i
  simp [zeroAt, ← eq]

/-- Distance from the bottom of the projected chain, capped by the
space left on the new axis. -/
def offset (b : I → ℕ) (i : I) (low : (I → ℕ) → ℕ) (x : I → ℕ) :=
  min (total (zeroAt x i) - low (zeroAt x i)) (b i - x i)

theorem comparable {low : (I → ℕ) → ℕ} (hx : x ≤ b)
    (lo : low (zeroAt x i) ≤ total (zeroAt x i))
    (le : zeroAt x i ≤ zeroAt y i)
    (same : low (zeroAt x i) = low (zeroAt y i))
    (eq : offset b i low x = offset b i low y) : x ≤ y ∨ y ≤ x := by
  by_cases h : x i ≤ y i
  · exact .inl (lift_le le h)
  have monotone := total_mono le
  have cap : x i ≤ b i := hx i
  have equal : total (zeroAt x i) = total (zeroAt y i) := by
    unfold offset at eq
    omega
  exact .inr (lift_le (eq_of_total_eq le equal).symm.le (le_of_not_ge h))

/-- In the rectangle of positions v on a chain and heights u on the
new axis, first increase u along v = t, then increase v along u = B - t. -/
theorem position {N B a t z : ℕ} (left : a + t + a ≤ N) (top : t ≤ B)
    (lo : a + t ≤ z) (hi : z + (a + t) ≤ N + B) :
    let v := max t (z - a - (B - t))
    let u := z - a - v
    a + v + a ≤ N ∧ u ≤ B ∧ min v (B - u) = t ∧ a + v + u = z := by
  dsimp
  omega

end Box

open Box
variable {key : (I → ℕ) → List ℕ} {low : (I → ℕ) → ℕ}

/-- Extend each projected chain across an axis, using a common offset
for the new chain label and the increase in its lowest rank. -/
theorem Symmetric.extend (i : I) (H : Symmetric (zeroAt b i) key low) :
    Symmetric b (fun x => offset b i low x :: key (zeroAt x i))
      (fun x => low (zeroAt x i) + offset b i low x) := by
  have totalBox := total_zeroAt b i
  constructor
  · intro x hx
    have totalPoint := total_zeroAt x i
    have cap : x i ≤ b i := hx i
    obtain ⟨lo, hi⟩ := H.valid _ (zeroAt_mono i hx)
    dsimp only [offset]
    omega
  · intro x hx y hy e
    obtain ⟨off, label⟩ := List.cons.inj e
    exact congrArg₂ Nat.add (H.const _ (zeroAt_mono i hx) _ (zeroAt_mono i hy) label) off
  · intro x hx y hy e
    obtain ⟨off, label⟩ := List.cons.inj e
    have px := zeroAt_mono i hx
    have py := zeroAt_mono i hy
    have same := H.const _ px _ py label
    rcases H.chain _ px _ py label with le | le
    · exact comparable hx (H.valid _ px).1 le same off
    exact (comparable hy (H.valid _ py).1 le same.symm off.symm).symm
  · intro x hx z lo hi
    let q := zeroAt x i
    let a := low q
    let t := offset b i low x
    have px : q ≤ zeroAt b i := zeroAt_mono i hx
    obtain ⟨l, r⟩ := H.valid q px
    have left : a + t + a ≤ total (zeroAt b i) := by
      change low q + min (total q - low q) (b i - x i) + low q ≤ _
      omega
    have top : t ≤ b i := (min_le_right _ _).trans (Nat.sub_le _ _)
    let v := max t (z - a - (b i - t))
    let u := z - a - v
    have data : a + v + a ≤ total (zeroAt b i) ∧ u ≤ b i ∧
        min v (b i - u) = t ∧ a + v + u = z :=
      position left top lo (by rw [totalBox]; exact hi)
    obtain ⟨fit, cap, off, rank⟩ := data
    obtain ⟨y, hy, label, atRank⟩ := H.full q px (a + v) (Nat.le_add_right _ _) fit
    have same : low y = a := H.const _ hy _ px label
    let w := Function.update y i u
    have proj : zeroAt w i = y := restore hy u
    have axis : w i = u := Function.update_self _ _ _
    have eq : offset b i low w = t := by
      unfold offset
      rw [proj, axis, same, atRank, Nat.add_sub_cancel_left]
      exact off
    refine ⟨w, lift_le (by rw [proj]; exact hy) (axis.trans_le cap), ?_, ?_⟩
    · rw [eq, proj]
      exact congrArg (List.cons t) label
    rw [← total_zeroAt w i, proj, axis, atRank]
    exact rank

/-- Given an enumeration of the active axes, compute the chain label
and its lowest rank. Repeated coordinates contribute zero after the
first occurrence. -/
def chainCode : List I → (I → ℕ) → (I → ℕ) → List ℕ × ℕ
  | [], _, _ => ([], 0)
  | i :: l, b, x =>
    let q := zeroAt x i
    let (key, low) := chainCode l (zeroAt b i) q
    let t := min (total q - low) (b i - x i)
    (t :: key, low + t)

omit [Fintype I] in
theorem Box.cover_tail {l : List I} (cover : ∀ j, b j ≠ 0 → j ∈ i :: l) :
    ∀ j, zeroAt b i j ≠ 0 → j ∈ l := by
  intro j h
  by_cases e : j = i
  · simp [zeroAt, e] at h
  have pos : b j ≠ 0 := by simpa [zeroAt, e] using h
  exact (List.mem_cons.mp (cover j pos)).resolve_left e

theorem chainCode_spec (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) :
    Symmetric b (fun x => (chainCode l b x).1) (fun x => (chainCode l b x).2) := by
  induction l generalizing b with
  | nil =>
    have eq (i) : b i = 0 := by
      by_contra h
      exact List.not_mem_nil (cover i h)
    have zero : b = 0 := funext eq
    subst b
    have pt (x : I → ℕ) (hx : x ≤ 0) : x = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero (hx i)
    constructor
    · intro x hx
      simp [pt x hx, chainCode, total]
    · intros; rfl
    · intro x hx y hy _
      exact .inl ((pt x hx).trans (pt y hy).symm).le
    · intro x _ z _ hi
      simp [chainCode, total] at hi
      exact ⟨0, le_rfl, rfl, by simp [total, hi]⟩
  | cons i l ih =>
    exact (ih (cover_tail cover)).extend i

theorem symmetric_box (b : I → ℕ) : ∃ key low, Symmetric b key low := by
  exact ⟨_, _, chainCode_spec (univ : Finset I).toList (by simp)⟩

theorem middle_thin (b : I → ℕ) : Thin (middle b) := by
  intro x hx y hy le
  exact eq_of_total_eq le ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem Symmetric.meets_middle (H : Symmetric b key low) (hx : x ≤ b) :
    ∃! y, y ∈ middle b ∧ key y = key x := by
  obtain ⟨lo, hi⟩ := H.valid x hx
  obtain ⟨y, hy, label, rank⟩ := H.full x hx (total b / 2) (by omega) (by omega)
  have mem : y ∈ middle b := mem_filter.mpr ⟨mem_box.mpr hy, rank⟩
  refine ⟨y, ⟨mem, label⟩, ?_⟩
  rintro z ⟨hz, eq⟩
  rcases H.chain z (mem_box.mp (mem_filter.mp hz).1) y hy (eq.trans label.symm) with le | le
  · exact middle_thin _ _ hz _ mem le
  exact (middle_thin _ _ mem _ hz le).symm

theorem Symmetric.injective (H : Symmetric b key low) {A : Finset (I → ℕ)}
    (s : A ⊆ box b) (thin : Thin A) : Set.InjOn key ↑A := by
  intro x hx y hy e
  rcases H.chain x (mem_box.mp (s hx)) y (mem_box.mp (s hy)) e with le | le
  · exact thin _ hx _ hy le
  exact (thin _ hy _ hx le).symm

theorem Symmetric.keys (H : Symmetric b key low) :
    (box b).image key = (middle b).image key := by
  apply Subset.antisymm _ (image_mono key (filter_subset _ _))
  intro k hk
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
  exact mem_image.mpr (H.meets_middle (mem_box.mp hx)).exists

theorem box_width (b : I → ℕ) (k : ℕ) : WidthLE (box b) k ↔ (middle b).card ≤ k := by
  refine ⟨fun h => h _ (filter_subset _ _) (middle_thin b), ?_⟩
  intro bound A s thin
  obtain ⟨key, low, H⟩ := symmetric_box b
  rw [← card_image_of_injOn (H.injective s thin)]
  apply le_trans (card_le_card (image_mono (f := key) s))
  rw [H.keys]
  exact card_image_le.trans bound

theorem price_count (b : I → ℕ) (k : ℕ) :
    Supports (box b) Tiered k ↔ (middle b).card ≤ k := by
  rw [tiered_probes, box_width]

theorem diminishing_count (b : I → ℕ) (k : ℕ) :
    Supports (box b) (fun p => Monotone p ∧ Diminishing p) k ↔ (middle b).card ≤ k := by
  rw [diminishing_probes, box_width]

section Decode

/-- The sum of the offsets recovers the starting rank from the key. -/
theorem chainCode_sum (l : List I) (b x : I → ℕ) :
    (chainCode l b x).1.sum = (chainCode l b x).2 := by
  induction l generalizing b x with
  | nil => rfl
  | cons i l ih =>
    simp only [chainCode, List.sum_cons, ih]
    exact Nat.add_comm _ _

/-- Decode a point directly from a chain key and an admissible rank. -/
def chainPoint : List I → (I → ℕ) → List ℕ → ℕ → (I → ℕ)
  | [], _, _, _ => 0
  | _ :: _, _, [], _ => 0
  | i :: l, b, t :: rest, z =>
    let a := rest.sum
    let v := max t (z - a - (b i - t))
    let u := z - a - v
    Function.update (chainPoint l (zeroAt b i) rest (a + v)) i u

theorem Box.decode_step {a Q B u : ℕ} (lo : a ≤ Q) (hi : u ≤ B) :
    let t := min (Q - a) (B - u)
    let v := max t (Q + u - a - (B - t))
    a + v = Q ∧ Q + u - a - v = u := by
  dsimp
  omega

theorem chainPoint_inv (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) (hx : x ≤ b) :
    chainPoint l b (chainCode l b x).1 (total x) = x := by
  induction l generalizing b x with
  | nil =>
    ext i
    have cap : b i = 0 := by
      by_contra h
      exact List.not_mem_nil (cover i h)
    have h : x i ≤ b i := hx i
    exact (Nat.eq_zero_of_le_zero (h.trans_eq cap)).symm
  | cons i l ih =>
    have px := zeroAt_mono i hx
    have lo := ((chainCode_spec l (cover_tail cover)).valid _ px).1
    obtain ⟨rank, axis⟩ := decode_step lo (show x i ≤ b i from hx i)
    simp only [chainCode, chainPoint, chainCode_sum]
    rw [← total_zeroAt x i, rank, axis, ih (cover_tail cover) px]
    simp [zeroAt]

theorem chainPoint_spec (l : List I) (cover : ∀ i, b i ≠ 0 → i ∈ l) (hx : x ≤ b)
    (z : ℕ) (lo : (chainCode l b x).2 ≤ z) (hi : z + (chainCode l b x).2 ≤ total b) :
    let y := chainPoint l b (chainCode l b x).1 z
    y ≤ b ∧ (chainCode l b y).1 = (chainCode l b x).1 ∧ total y = z := by
  obtain ⟨y, hy, eq, rank⟩ := (chainCode_spec l cover).full x hx z lo hi
  have point : chainPoint l b (chainCode l b x).1 z = y := by
    rw [← eq, ← rank, chainPoint_inv l cover hy]
  rw [point]
  exact ⟨hy, eq, rank⟩

end Decode

end AlgorithmAnalysis.Profile
