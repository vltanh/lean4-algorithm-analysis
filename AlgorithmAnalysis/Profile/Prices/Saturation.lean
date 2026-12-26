module
public import AlgorithmAnalysis.Profile.Prices.Range

/-!
# The price of exposing a point on every level

Among diminishing prices exposing some point at every rank, the
minimum span is the volume of the box minus one. A linear mixed-radix
order attains the bound. A prescribed chain can require a larger span.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b p : I → ℕ} {f : (I → ℕ) → ℕ}

/-- The exposed points contain a chain from zero to the top with unit steps. -/
def Saturated (b : I → ℕ) (f : (I → ℕ) → ℕ) :=
  ∀ r ≤ total b, ∃ p ≤ b, total p = r ∧ Exposes (box b) f p

namespace Saturated

def corner (b p : I → ℕ) (S : Finset I) : I → ℕ :=
  fun i => if i ∈ S then b i else p i

theorem step (sat : Saturated b f) (pb : p ≤ b) (e : Exposes (box b) f p)
    (sm : total p < total b) :
    ∃ i, p + Pi.single i 1 ≤ b ∧ Exposes (box b) f (p + Pi.single i 1) := by
  obtain ⟨t,tb,r,h⟩ := sat (total p + 1) sm
  have pt : p ≤ t := by
    rcases le_total (f p) (f t) with le|le
    · exact e _ (mem_box.mpr tb) le
    · have a := total_mono (h _ (mem_box.mpr pb) le)
      omega
  have no : ¬ t ≤ p := fun o => by have := total_mono o; omega
  obtain ⟨i,gap⟩ := not_forall.mp (Pi.le_def.not.mp no)
  have eq := eq_of_total_eq (add_single_le pt (lt_of_not_ge gap)) ((total_single p i).trans r.symm)
  exact ⟨i,eq.symm ▸ tb,eq.symm ▸ h⟩

omit [Fintype I] in
private theorem avoid {i : I} {S : Finset I} (hi : i ∉ S) (d : Diminishing f) (pb : p ≤ b)
    (h : f (p + Pi.single i 1) + (∏ j ∈ S, (b j - (p + Pi.single i 1 : I → ℕ) j + 1)) ≤
      f (corner b (p + Pi.single i 1) S) + 1) :
    f p + (∏ j ∈ S, (b j - p j + 1)) ≤ f (corner b p S) + 1 := by
  have change : corner b (p + Pi.single i 1) S = corner b p S + Pi.single i 1 := by
    ext j
    by_cases eq : j = i
    · subst j; simp [corner,hi]
    simp [corner,eq]
  have prod : (∏ j ∈ S, (b j - (p + Pi.single i 1 : I → ℕ) j + 1)) =
      ∏ j ∈ S, (b j - p j + 1) := by
    refine prod_congr rfl fun j hj => ?_
    have ne : j ≠ i := by rintro rfl; exact hi hj
    simp [ne]
  have le : p ≤ corner b p S := by
    intro j
    simp only [corner]
    split
    · exact pb j
    · exact le_rfl
  have dr := d _ _ le (Pi.single i 1)
  rw [prod,change] at h
  omega

omit [Fintype I] in
theorem volume_step {i : I} {S : Finset I} (hi : i ∈ S)
    (tb : p + Pi.single i 1 ≤ b) : (∏ j ∈ S, (b j - p j + 1)) =
    (∏ j ∈ S, (b j - (p + Pi.single i 1 : I → ℕ) j + 1)) +
    ∏ j ∈ S.erase i, (b j - p j + 1) := by
  have atI : p i + 1 ≤ b i := by simpa using tb i
  conv => lhs; rw [← prod_erase_mul S _ hi]
  conv => rhs; lhs; rw [← prod_erase_mul S _ hi]
  have rest : (∏ j ∈ S.erase i, (b j - (p + Pi.single i 1 : I → ℕ) j + 1)) =
      ∏ j ∈ S.erase i, (b j - p j + 1) :=
    prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [rest, ← Nat.mul_succ]
  congr 1
  simp only [Pi.add_apply, Pi.single_eq_same]
  omega

/-- Increments from each exposed point on every subbox through that point. -/
theorem face (sat : Saturated b f) (d : Diminishing f) (pb : p ≤ b)
    (e : Exposes (box b) f p) (S : Finset I) :
    f p + (∏ j ∈ S, (b j - p j + 1)) ≤ f (corner b p S) + 1 := by
  suffices ∀ n, total b ≤ total p + n →
      f p + (∏ j ∈ S, (b j - p j + 1)) ≤ f (corner b p S) + 1 from
    this _ (Nat.le_add_left _ _)
  intro n
  induction n generalizing p S with
  | zero =>
    intro le
    have eq := eq_of_total_eq pb (le_antisymm (total_mono pb) (by omega))
    subst p
    simp [show corner b b S = b from funext fun j => by simp [corner]]
  | succ n ih =>
    intro le
    by_cases full : total b ≤ total p
    · have eq := eq_of_total_eq pb (le_antisymm (total_mono pb) full)
      subst p
      simp [show corner b b S = b from funext fun j => by simp [corner]]
    obtain ⟨i,tb,ex⟩ := sat.step pb e (by omega)
    have tail := ih tb ex
    have enough : total b ≤ total (p + Pi.single i 1) + n := by rw [total_single]; omega
    by_cases hi : i ∈ S
    case neg => exact avoid hi d pb (tail S enough)
    have other := avoid (notMem_erase i S) d pb (tail (S.erase i) enough)
    have lt : f (corner b p (S.erase i)) < f (p + Pi.single i 1) := by
      apply lt_of_not_ge
      intro h
      have fit : corner b p (S.erase i) ≤ b := by
        intro j
        simp only [corner]
        split
        · exact le_rfl
        · exact pb j
      have bad := ex _ (mem_box.mpr fit) h i
      simp [corner] at bad
    have same : corner b (p + Pi.single i 1) S = corner b p S := by
      ext j
      by_cases eq : j = i
      · subst j; simp [corner,hi]
      simp [corner,eq]
    have first := tail S enough
    rw [same] at first
    rw [volume_step hi tb]
    omega

theorem lower (sat : Saturated b f) (d : Diminishing f) :
    f 0 + (∏ i, (b i + 1)) ≤ f b + 1 := by
  have e : Exposes (box b) f 0 := fun _ _ _ _ => Nat.zero_le _
  simpa [show corner b 0 univ = b from funext fun j => by simp [corner]] using
    sat.face (p := 0) d (fun _ => Nat.zero_le _) e univ

open Box

/-- Put the most significant axis first. Zeroing it in the remaining
box makes repeated entries in the axis list harmless. -/
def positional (b : I → ℕ) : List I → I → ℕ
  | [] => 0
  | i :: l =>
      let c := zeroAt b i
      let w := positional c l
      Function.update w i (price w c + 1)

theorem price_at (w x : I → ℕ) (i : I) (a : ℕ) :
    price (Function.update w i a) x = price w (zeroAt x i) + a * x i := by
  have eq : (∑ j ∈ univ.erase i, Function.update w i a j * x j) =
      ∑ j ∈ univ.erase i, w j * zeroAt x i j :=
    sum_congr rfl fun j hj => by simp [zeroAt,(mem_erase.mp hj).1]
  unfold price
  rw [← sum_erase_add univ (fun j => Function.update w i a j * x j) (mem_univ i),
    ← sum_erase_add univ (fun j => w j * zeroAt x i j) (mem_univ i), eq]
  simp [zeroAt]

private theorem extend {w : I → ℕ} (i : I)
    (sat : Saturated (zeroAt b i) (price w)) :
    Saturated b (price (Function.update w i (price w (zeroAt b i) + 1))) := by
  intro r hr
  let c := zeroAt b i
  let a := price w c + 1
  have rem : r - b i ≤ total c := by
    have eq : total c + b i = total b := total_zeroAt b i
    omega
  obtain ⟨x,xc,rx,ex⟩ := sat (r - b i) rem
  let t := Function.update x i (min r (b i))
  have xi : x i = 0 := Nat.eq_zero_of_le_zero (by simpa [zeroAt] using xc i)
  have tc : zeroAt t i = x := by
    ext j
    by_cases eq : j = i
    · subst j; simp [t,zeroAt,xi]
    simp [t,zeroAt,eq]
  have ti : t i = min r (b i) := Function.update_self _ _ _
  refine ⟨t,update_le_iff.mpr ⟨min_le_right _ _,fun j ne => by
    simpa [zeroAt,ne] using xc j⟩,?_,?_⟩
  · have q := total_zeroAt t i
    rw [tc,ti] at q
    omega
  intro y hy le
  have yb := mem_box.mp hy
  have yc : zeroAt y i ≤ c := zeroAt_mono _ yb
  change price (Function.update w i a) t ≤ price (Function.update w i a) y at le
  rw [price_at,price_at,tc] at le
  have first : t i ≤ y i := by
    by_contra! lt
    have big := Nat.mul_le_mul_left a (show y i + 1 ≤ t i from lt)
    rw [Nat.mul_succ] at big
    have small : price w (zeroAt y i) < a := Nat.lt_succ_of_le (price_mono _ yc)
    omega
  refine lift_le ?_ first
  rw [tc]
  by_cases h : b i ≤ r
  · have eq : t i = y i := le_antisymm first ((yb i).trans (by rw [ti,min_eq_right h]))
    rw [eq] at le
    exact ex _ (mem_box.mpr yc) (Nat.le_of_add_le_add_right le)
  · have xz : (0 : I → ℕ) = x := eq_of_total_eq (fun _ => Nat.zero_le _) (by
      have : total (0 : I → ℕ) = 0 := by simp [total]
      omega)
    rw [← xz]
    exact fun _ => Nat.zero_le _

theorem volume (b : I → ℕ) (i : I) :
    (∏ j, (zeroAt b i j + 1)) * (b i + 1) = ∏ j, (b j + 1) := by
  have eq : (∏ j ∈ univ.erase i, (zeroAt b i j + 1)) = ∏ j ∈ univ.erase i, (b j + 1) :=
    prod_congr rfl fun j hj => by simp [zeroAt,(mem_erase.mp hj).1]
  rw [← prod_erase_mul univ (fun j => zeroAt b i j + 1) (mem_univ i),eq]
  simpa [zeroAt] using prod_erase_mul univ (fun j => b j + 1) (mem_univ i)

theorem positional_spec (axes : List I) (cover : ∀ i, b i ≠ 0 → i ∈ axes) :
    Saturated b (price (positional b axes)) ∧
    price (positional b axes) b + 1 = ∏ i, (b i + 1) := by
  induction axes generalizing b with
  | nil =>
    have bz : b = 0 := funext fun i => by
      by_contra ne
      exact List.not_mem_nil (cover i ne)
    subst b
    refine ⟨?_,by simp [price,positional]⟩
    intro r hr
    have z : total (0 : I → ℕ) = 0 := by simp [total]
    exact ⟨0,le_rfl,by omega,fun _ _ _ _ => Nat.zero_le _⟩
  | cons i axes ih =>
    obtain ⟨sat,eq⟩ := ih (b := zeroAt b i) (Box.cover_tail cover)
    unfold positional
    refine ⟨extend i sat, ?_⟩
    dsimp only
    rw [price_at, ← volume b i, ← eq, Nat.mul_succ]
    omega

end Saturated
end AlgorithmAnalysis.Profile
