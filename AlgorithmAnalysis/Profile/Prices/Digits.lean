module
public import AlgorithmAnalysis.Profile.Prices.Minimum

/-!
# Mixed-radix bounds for marginal prices

An increase of d units in a target chain contributes at most a factor
of d + 1 to the remaining price range. The product is exact when each
coordinate increases at most once. If a coordinate increases at separate
steps, the resulting bound is strict.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def digits (p : I → ℕ) : List (I → ℕ) → ℕ
  | [] => 1
  | t :: ts => (total t - total p + 1) * digits t ts

variable {l : List (I → ℕ)} {p b t u : I → ℕ}

/-- Remaining reward along one coordinate. -/
def axisRoom (b t : I → ℕ) (w : Rates I) (i : I) :=
  ∑ r ∈ range (b i - t i), w i (t i + r)

omit [Fintype I] [DecidableEq I] in
theorem axisRoom_add (tb : t ≤ b) (w : Rates I) (i : I) :
    (∑ r ∈ range (t i), w i r) + axisRoom b t w i = ∑ r ∈ range (b i), w i r := by
  rw [axisRoom, ← sum_range_add, Nat.add_sub_of_le (tb i)]

omit [Fintype I] [DecidableEq I] in
theorem axisRoom_anti (tu : t ≤ u) (ub : u ≤ b) (w : Rates I) (i : I) :
    axisRoom b u w i ≤ axisRoom b t w i := by
  have start : (∑ r ∈ range (t i), w i r) ≤ ∑ r ∈ range (u i), w i r :=
    sum_le_sum_of_subset (range_mono (tu i))
  have first := axisRoom_add (tu.trans ub) w i
  have second := axisRoom_add ub w i
  omega

theorem room_anti (tu : t ≤ u) (ub : u ≤ b) (w : Rates I) (i : I) :
    room b u w i ≤ room b t w i :=
  sum_le_sum fun j _ => axisRoom_anti tu ub w j

theorem room_split (tb : t ≤ b) (w : Rates I) (i : I) :
    room b t w i + axisRoom b t w i = fee w b - fee w t := by
  have sum : fee w t + (∑ j, axisRoom b t w j) = fee w b := by
    rw [fee, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => axisRoom_add tb w j
  rw [← sum_erase_add _ _ (mem_univ i)] at sum
  exact (Nat.sub_eq_of_eq_add' sum.symm).symm

/-- A target below every remaining target imposes a marginal at least
as large as any previously imposed marginal on the same coordinate. -/
theorem rates_bound (h : ∀ u ∈ l, u ≤ b) (low : ∀ u ∈ l, t ≤ u) (i : I) (r : ℕ) :
    rates b l i r ≤ room b t (rates b l) i + 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons u l ih =>
    have prev := ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))
      (fun _ hu => low _ (List.mem_cons_of_mem _ hu))
    have smaller := room_anti (low u List.mem_cons_self) (h u List.mem_cons_self) (rates b l) i
    have larger := room_mono t b i (le_impose b u (rates b l))
    rw [rates, impose]
    split <;> omega

theorem impose_exact (h : ∀ u ∈ l, u ≤ b) (low : ∀ u ∈ l, t ≤ u)
    (i : I) (r : ℕ) (early : r < t i) :
    impose b t (rates b l) i r = room b t (rates b l) i + 1 := by
  rw [impose, ite_eq_left early, max_eq_right (rates_bound h low i r)]

/-- All units from p to t in the same coordinate have the same rate. -/
theorem fee_block (pt : p ≤ t) (h : ∀ u ∈ l, u ≤ b) (low : ∀ u ∈ l, t ≤ u) :
    let w := rates b l
    fee (impose b t w) t =
      fee (impose b t w) p + ∑ i, (t i - p i) * (room b t w i + 1) := by
  have eq : p + (t - p) = t := funext fun i => Nat.add_sub_of_le (pt i)
  have step := fee_increment (impose b t (rates b l)) p (t - p)
  rw [eq] at step
  dsimp only
  rw [step]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  have fixed (r) (hr : r ∈ range (t i - p i)) :
      impose b t (rates b l) i (p i + r) = room b t (rates b l) i + 1 := by
    have lt := mem_range.mp hr
    exact impose_exact h low i _ (by omega)
  rw [sum_congr rfl fixed]
  simp

omit [DecidableEq I] in
theorem total_gap (pt : p ≤ t) : ∑ i, (t i - p i) = total t - total p := by
  have add : total p + (∑ i, (t i - p i)) = total t := by
    rw [total, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.add_sub_of_le (pt i)
  omega

/-- Units added on an axis need only dominate future rewards on
other axes. The sum below records the part excluded from the product. -/
def overlap (b p t : I → ℕ) (w : Rates I) :=
  ∑ i, (t i - p i) * axisRoom b t w i

theorem rates_step (pt : p ≤ t) (tb : t ≤ b) (h : ∀ u ∈ l, u ≤ b)
    (low : ∀ u ∈ l, t ≤ u) :
    let w := rates b l
    let v := rates b (t :: l)
    fee v b - fee v p + 1 + overlap b p t w =
      (total t - total p + 1) * (fee w b - fee w t + 1) := by
  let w := rates b l
  have extra : (∑ i, (t i - p i) * (room b t w i + 1)) + overlap b p t w =
      (total t - total p) * (fee w b - fee w t + 1) := by
    rw [overlap, ← sum_add_distrib, ← total_gap pt, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← Nat.mul_add, Nat.add_right_comm, room_split tb]
  have above := fee_above w b t b
  rw [inf_eq_right.mpr tb] at above
  have block : fee (impose b t w) t =
      fee (impose b t w) p + ∑ i, (t i - p i) * (room b t w i + 1) := fee_block pt h low
  have mono := fee_mono w tb
  have full := fee_mono (impose b t w) (pt.trans tb)
  change fee (impose b t w) b - fee (impose b t w) p + 1 + overlap b p t w =
    (total t - total p + 1) * (fee w b - fee w t + 1)
  rw [Nat.succ_mul]
  omega

theorem rates_pos_iff (b : I → ℕ) (l : List (I → ℕ)) (i : I) (r : ℕ) :
    0 < rates b l i r ↔ ∃ u ∈ l, r < u i := by
  induction l with
  | nil => simp [rates]
  | cons u l ih =>
    rw [rates, impose, List.exists_mem_cons_iff]
    split
    next lt => exact iff_of_true (by omega) (.inl lt)
    next ge => simpa only [ge, false_or] using ih

theorem axisRoom_zero (h : ∀ u ∈ l, u ≤ b) (t : I → ℕ) (i : I) :
    axisRoom b t (rates b l) i = 0 ↔ ∀ u ∈ l, u i ≤ t i := by
  rw [axisRoom, sum_eq_zero_iff]
  constructor
  · intro zero u hu
    by_contra! gt
    have bound : u i ≤ b i := h u hu i
    have first := zero 0 (mem_range.mpr (by omega))
    rw [Nat.add_zero] at first
    exact ((rates_pos_iff _ _ _ _).mpr ⟨u, hu, gt⟩).ne' first
  intro same r _
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨u, hu, lt⟩ := (rates_pos_iff _ _ _ _).mp pos
  exact lt.not_ge ((same u hu).trans (Nat.le_add_right _ _))

theorem overlap_zero (h : ∀ u ∈ l, u ≤ b) (p t : I → ℕ) :
    overlap b p t (rates b l) = 0 ↔ ∀ i, p i < t i → ∀ u ∈ l, u i ≤ t i := by
  simp only [overlap, sum_eq_zero_iff, mem_univ, forall_const, Nat.mul_eq_zero,
    Nat.sub_eq_zero_iff_le, axisRoom_zero h]
  constructor
  · intro z i lt
    exact (z i).resolve_left lt.not_ge
  intro only i
  exact (le_or_gt (t i) (p i)).imp_right (only i)

/-- Once a coordinate increases, all later targets keep that coordinate
at the attained level on a nondecreasing chain. -/
def SingleJump (p : I → ℕ) : List (I → ℕ) → Prop
  | [] => True
  | t :: ts => (∀ i, p i < t i → ∀ u ∈ ts, u i ≤ t i) ∧ SingleJump t ts

theorem rates_digits_spec (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) :
    fee (rates b l) b - fee (rates b l) p + 1 ≤ digits p l ∧
    (fee (rates b l) b - fee (rates b l) p + 1 = digits p l ↔ SingleJump p l) := by
  induction l generalizing p with
  | nil => simp [rates, fee, digits, SingleJump]
  | cons t l ih =>
    obtain ⟨order, rest⟩ := List.pairwise_cons.mp chain
    have hb : ∀ u ∈ l, u ≤ b := fun _ hu => h _ (List.mem_cons_of_mem _ hu)
    obtain ⟨bound, eq⟩ := ih rest hb order
    have step := rates_step (low _ List.mem_cons_self) (h _ List.mem_cons_self) hb order
    dsimp only at step
    have upper := Nat.mul_le_mul_left (total t - total p + 1) bound
    rw [digits, SingleJump, ← overlap_zero hb, ← eq,
      ← Nat.mul_left_cancel_iff (k := digits t l)
        (show 0 < total t - total p + 1 from Nat.succ_pos _)]
    omega

theorem rates_digits (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) :
    fee (rates b l) b - fee (rates b l) p + 1 ≤ digits p l :=
  (rates_digits_spec chain h low).1

theorem rates_digits_iff (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) :
    fee (rates b l) b - fee (rates b l) p + 1 = digits p l ↔ SingleJump p l :=
  (rates_digits_spec chain h low).2

omit [Fintype I] [DecidableEq I] in
theorem singleJump_of_small (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) (small : ∀ i, b i ≤ p i + 1) : SingleJump p l := by
  induction l generalizing p with
  | nil => trivial
  | cons t l ih =>
    obtain ⟨order, rest⟩ := List.pairwise_cons.mp chain
    have hb : ∀ u ∈ l, u ≤ b := fun _ hu => h _ (List.mem_cons_of_mem _ hu)
    have pt := low t List.mem_cons_self
    refine ⟨?_, ih rest hb order (fun i => (small i).trans (Nat.succ_le_succ (pt i)))⟩
    exact fun i lt u hu => (hb u hu i).trans ((small i).trans lt)

theorem bits_digits (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) (small : ∀ i, b i ≤ 1) :
    fee (rates b l) b - fee (rates b l) p + 1 = digits p l :=
  (rates_digits_iff chain h low).mpr
    (singleJump_of_small chain h low fun i => (small i).trans (Nat.succ_pos _))

omit [DecidableEq I] in
theorem split_power (pt : p ≤ t) (tb : t ≤ b) :
    2 ^ (total b - total p) = 2 ^ (total t - total p) * 2 ^ (total b - total t) := by
  have first := total_mono pt
  have second := total_mono tb
  rw [← Nat.pow_add]
  congr 1
  omega

omit [DecidableEq I] in
theorem digits_le (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) :
    digits p l ≤ 2 ^ (total b - total p) := by
  induction l generalizing p with
  | nil => exact Nat.one_le_two_pow
  | cons t l ih =>
    obtain ⟨order, rest⟩ := List.pairwise_cons.mp chain
    rw [digits, split_power (low _ List.mem_cons_self) (h _ List.mem_cons_self)]
    exact Nat.mul_le_mul Nat.lt_two_pow_self
      (ih rest (fun _ hu => h _ (List.mem_cons_of_mem _ hu)) order)

theorem fee_bits (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b) :
    fee (rates b l) b < 2 ^ total b := by
  have zero : ∀ t ∈ l, (0 : I → ℕ) ≤ t := fun _ _ _ => Nat.zero_le _
  have bound := (rates_digits chain h zero).trans (digits_le chain h zero)
  simpa [fee, total] using bound

/-- All ranks between p and b occur, allowing repeated targets. -/
def UnitSteps (p b : I → ℕ) : List (I → ℕ) → Prop
  | [] => p = b
  | t :: ts => total t ≤ total p + 1 ∧ UnitSteps t b ts

theorem factor_eq (d : ℕ) : d + 1 = 2 ^ d ↔ d ≤ 1 := by
  cases d with
  | zero => decide
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      have le := Nat.lt_two_pow_self (n := d + 1)
      rw [Nat.pow_succ]
      omega

omit [DecidableEq I] in
theorem digits_eq_iff (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) (pb : p ≤ b) :
    digits p l = 2 ^ (total b - total p) ↔ UnitSteps p b l := by
  induction l generalizing p with
  | nil =>
    rw [UnitSteps, digits, eq_comm, Nat.pow_eq_one]
    have le := total_mono pb
    constructor
    · intro eq
      exact eq_of_total_eq pb (by omega)
    rintro rfl
    simp
  | cons t l ih =>
    obtain ⟨order, rest⟩ := List.pairwise_cons.mp chain
    have hb : ∀ u ∈ l, u ≤ b := fun _ hu => h _ (List.mem_cons_of_mem _ hu)
    have tb := h _ List.mem_cons_self
    have bound := digits_le rest hb order
    have first : total t - total p + 1 ≤ 2 ^ (total t - total p) := Nat.lt_two_pow_self
    rw [digits, split_power (low _ List.mem_cons_self) tb, UnitSteps, ← ih rest hb order tb]
    constructor
    · intro eq
      have a := Nat.mul_le_mul_left (total t - total p + 1) bound
      have c := Nat.mul_le_mul_right (2 ^ (total b - total t)) first
      have same := Nat.mul_right_cancel (Nat.two_pow_pos _) (le_antisymm c (eq.symm.trans_le a))
      rw [← same, Nat.mul_left_cancel_iff (Nat.succ_pos _)] at eq
      exact ⟨by have := (factor_eq _).mp same; omega, eq⟩
    rintro ⟨small, eq⟩
    rw [eq, (factor_eq _).mpr (by omega)]

omit [DecidableEq I] in
theorem UnitSteps.top (steps : UnitSteps p b l) : p = b ∨ b ∈ l := by
  induction l generalizing p with
  | nil => exact .inl steps
  | cons t l ih =>
    rw [UnitSteps] at steps
    right
    rw [List.mem_cons]
    exact (ih steps.2).imp_left Eq.symm

theorem UnitSteps.small (steps : UnitSteps p b l) (once : SingleJump p l)
    (chain : l.Pairwise (· ≤ ·)) (low : ∀ t ∈ l, p ≤ t) : ∀ i, b i ≤ p i + 1 := by
  induction l generalizing p with
  | nil =>
    rw [UnitSteps] at steps
    subst b
    exact fun _ => Nat.le_succ _
  | cons t l ih =>
    obtain ⟨order, rest⟩ := List.pairwise_cons.mp chain
    obtain ⟨noMore, tail⟩ := (show _ ∧ SingleJump t l from once)
    rw [UnitSteps] at steps
    intro i
    by_cases lt : p i < t i
    · have near : t i ≤ p i + 1 := by
        have le := add_single_le (low _ List.mem_cons_self) lt
        have eq := eq_of_total_eq le
          (le_antisymm (total_mono le) (by rw [total_single]; exact steps.1))
        rw [← eq]
        simp
      rcases steps.2.top with eq | mem
      · rw [← eq]; exact near
      exact (noMore i lt b mem).trans near
    exact (ih steps.2 tail rest order i).trans (Nat.succ_le_succ (le_of_not_gt lt))

/-- Saturating the binary bound requires a Boolean interval and a
chain that visits every rank in it. -/
theorem fee_gap_eq_iff (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (low : ∀ t ∈ l, p ≤ t) (pb : p ≤ b) :
    fee (rates b l) b - fee (rates b l) p + 1 = 2 ^ (total b - total p) ↔
      (∀ i, b i ≤ p i + 1) ∧ UnitSteps p b l := by
  have a := rates_digits chain h low
  have d := digits_le chain h low
  constructor
  · intro eq
    have steps := (digits_eq_iff chain h low pb).mp (by omega)
    have once := (rates_digits_iff chain h low).mp (by omega)
    exact ⟨steps.small once chain low, steps⟩
  rintro ⟨small, steps⟩
  exact ((rates_digits_iff chain h low).mpr (singleJump_of_small chain h low small)).trans
    ((digits_eq_iff chain h low pb).mpr steps)

theorem fee_bits_eq_iff (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b) :
    fee (rates b l) b + 1 = 2 ^ total b ↔ (∀ i, b i ≤ 1) ∧ UnitSteps 0 b l := by
  have zero : ∀ t ∈ l, (0 : I → ℕ) ≤ t := fun _ _ _ => Nat.zero_le _
  simpa [fee, total] using fee_gap_eq_iff chain h zero (fun _ => Nat.zero_le _)

/-- Every monotone price with diminishing increments that exposes a
saturated Boolean chain needs a span of at least 2^(total b) - 1, even if it
depends jointly on all the coordinates. -/
theorem fee_bits_required (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (small : ∀ i, b i ≤ 1) (steps : UnitSteps 0 b l)
    {f : (I → ℕ) → ℕ} (mono : Monotone f) (d : Diminishing f)
    (ok : ∀ t ∈ l, Exposes (box b) f t) :
    f 0 + 2 ^ total b ≤ f b + 1 := by
  rw [← (fee_bits_eq_iff chain h).mpr ⟨small, steps⟩, ← Nat.add_assoc]
  exact Nat.succ_le_succ (fee_minimum chain h mono d ok b le_rfl)

theorem unitSteps_exist (pb : p ≤ b) :
    ∃ l, List.Pairwise (· ≤ ·) l ∧ (∀ t ∈ l, t ≤ b) ∧
      (∀ t ∈ l, p ≤ t) ∧ UnitSteps p b l := by
  suffices ∀ k, total b ≤ total p + k → ∃ l, List.Pairwise (· ≤ ·) l ∧
      (∀ t ∈ l, t ≤ b) ∧ (∀ t ∈ l, p ≤ t) ∧ UnitSteps p b l from
    this _ (Nat.le_add_left _ _)
  intro k
  induction k generalizing p with
  | zero =>
    intro cap
    exact ⟨[], .nil, by simp, by simp, eq_of_total_eq pb (le_antisymm (total_mono pb) cap)⟩
  | succ k ih =>
    intro cap
    by_cases rev : b ≤ p
    · exact ⟨[], .nil, by simp, by simp, le_antisymm pb rev⟩
    obtain ⟨i, gap⟩ := not_forall.mp (Pi.le_def.not.mp rev)
    let t := p + Pi.single i 1
    have pt : p ≤ t := fun j => Nat.le_add_right _ _
    have tb : t ≤ b := add_single_le pb (lt_of_not_ge gap)
    have next : total t = total p + 1 := total_single p i
    obtain ⟨l, chain, h, low, steps⟩ := ih tb (by omega)
    refine ⟨t :: l, List.pairwise_cons.mpr ⟨low, chain⟩, ?_, ?_, next.le, steps⟩
    · simpa using And.intro tb h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | e
    · exact pt
    exact pt.trans (low u e)

/-- The binary bound is attained by some chain exactly on Boolean boxes. -/
theorem fee_bits_attained_iff (b : I → ℕ) :
    (∃ l : List (I → ℕ), l.Pairwise (· ≤ ·) ∧ (∀ t ∈ l, t ≤ b) ∧
      fee (rates b l) b + 1 = 2 ^ total b) ↔ ∀ i, b i ≤ 1 := by
  constructor
  · rintro ⟨l, chain, h, eq⟩
    exact ((fee_bits_eq_iff chain h).mp eq).1
  intro small
  obtain ⟨l, chain, h, _, steps⟩ := unitSteps_exist (p := 0) (b := b) (fun _ => Nat.zero_le _)
  exact ⟨l, chain, h, (fee_bits_eq_iff chain h).mpr ⟨small, steps⟩⟩

end AlgorithmAnalysis.Profile
