module
public import AlgorithmAnalysis.Profile.Prices.Tariffs

/-!
# Pointwise minimum among prices with diminishing returns

The competitor can depend on all coordinates jointly. Below every remaining
target its increase to any larger point dominates that of the backwards
construction. The comparison at zero yields the pointwise result.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : Rates I} {t b x y : I → ℕ} {f : (I → ℕ) → ℕ}

theorem fee_single (w : Rates I) (x : I → ℕ) (i : I) :
    fee w (x + Pi.single i 1) = fee w x + w i (x i) := by
  rw [fee_increment, sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem total_single (x : I → ℕ) (i : I) : total (x + Pi.single i 1) = total x + 1 := by
  simp [total,sum_add_distrib]

omit [Fintype I] in
theorem add_single_le {i : I} (le : x ≤ y) (lt : x i < y i) :
    x + Pi.single i 1 ≤ y := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa using lt
  · simpa [eq] using le j

/-- Integrate lower bounds for unit increments on a subbox. -/
theorem fee_path
    (steps : ∀ x ≤ t, ∀ i, x i < t i → f x + w i (x i) ≤ f (x + Pi.single i 1))
    (xy : x ≤ y) (yt : y ≤ t) :
    f x + fee w y ≤ f y + fee w x := by
  suffices ∀ k, total y ≤ total x + k → f x + fee w y ≤ f y + fee w x from
    this _ (Nat.le_add_left _ _)
  intro k
  induction k generalizing x with
  | zero =>
    intro h
    have eq := eq_of_total_eq xy (le_antisymm (total_mono xy) h)
    rw [eq]
  | succ k ih =>
    intro h
    by_cases rev : y ≤ x
    · rw [le_antisymm xy rev]
    obtain ⟨i,lt⟩ := not_forall.mp (Pi.le_def.not.mp rev)
    have lt' := lt_of_not_ge lt
    have a := steps x (xy.trans yt) i (lt'.trans_le (yt i))
    have rest := ih (add_single_le xy lt') (by rw [total_single]; omega)
    rw [fee_single] at rest
    omega

/-- A comparison of increments starting below the targets. -/
def Minorant (b : I → ℕ) (l : List (I → ℕ)) (w : Rates I) (f : (I → ℕ) → ℕ) :=
  ∀ x y, x ≤ y → y ≤ b → (∀ t ∈ l, x ≤ t) →
    f x + fee w y ≤ f y + fee w x

variable {l : List (I → ℕ)}

theorem Minorant.gap (ih : Minorant b l w f) (order : ∀ t' ∈ l, t ≤ t')
    (tb : t ≤ b) (e : Exposes (box b) f t) (i : I) (pos : 0 < t i) :
    f (Function.update t i (t i-1)) + (room b t w i + 1) ≤ f t := by
  let a := Function.update t i (t i-1)
  let z := Function.update b i (t i-1)
  have low : a ≤ t := by
    intro j
    by_cases eq : j = i
    · subst j; simp [a]
    · simp [a,eq]
  have hi : z ≤ b := by
    intro j
    by_cases eq : j = i
    · subst j; simpa [z] using (Nat.sub_le (t i) 1).trans (tb i)
    · simp [z,eq]
  have az : a ≤ z := by
    intro j
    by_cases eq : j = i
    · subst j; simp [a,z]
    · simpa [a,z,eq] using tb j
  have extra := ih a z az hi (fun v hv => low.trans (order _ hv))
  have strict : f z < f t := by
    by_contra! bad
    have fail : t i ≤ t i-1 := by simpa [z] using e z (mem_box.mpr hi) bad i
    exact (Nat.sub_lt pos Nat.zero_lt_one).not_ge fail
  have last : a + Pi.single i 1 = t := by
    ext j
    by_cases eq : j = i
    · subst j; simp [a,Nat.sub_add_cancel pos]
    · simp [a,eq]
  have price : fee w t = fee w a + w i (t i-1) := by
    have q := fee_single w a i
    rw [last] at q
    simpa [a] using q
  have eq : fee w z + w i (t i-1) = fee w t + room b t w i := fee_update tb w i pos
  change f a + _ ≤ f t
  omega

theorem Minorant.impose_step (ih : Minorant b l w f) (order : ∀ t' ∈ l, t ≤ t')
    (tb : t ≤ b) (e : Exposes (box b) f t) (d : Diminishing f)
    (x : I → ℕ) (xt : x ≤ t) (i : I) (lt : x i < t i) :
    f x + impose b t w i (x i) ≤ f (x + Pi.single i 1) := by
  have lower := ih x _ (show x ≤ x + Pi.single i 1 from fun j => Nat.le_add_right _ _)
    ((add_single_le xt lt).trans tb) (fun v hv => xt.trans (order _ hv))
  rw [fee_single] at lower
  have pos := Nat.zero_lt_of_lt lt
  let a := Function.update t i (t i-1)
  have xa : x ≤ a := by
    intro j
    by_cases eq : j = i
    · subst j; simpa [a] using Nat.le_sub_one_of_lt lt
    · simpa [a,eq] using xt j
  have up : a + Pi.single i 1 = t := by
    ext j
    by_cases eq : j = i
    · subst j; simp [a,Nat.sub_add_cancel pos]
    · simp [a,eq]
  have bound : f a + (room b t w i + 1) ≤ f t := ih.gap order tb e i pos
  have sub := d x a xa (Pi.single i 1)
  rw [up] at sub
  rw [impose,ite_eq_left lt]
  omega

theorem fee_above (w : Rates I) (b t y : I → ℕ) :
    fee (impose b t w) y + fee w (y ⊓ t) = fee w y + fee (impose b t w) (y ⊓ t) := by
  let z := y ⊓ t
  let r := fun i => y i - z i
  have eq : z + r = y := by
    ext i
    exact Nat.add_sub_of_le (show z i ≤ y i from min_le_left _ _)
  have extra :
      (∑ i, ∑ j ∈ range (r i), impose b t w i (z i+j)) =
      ∑ i, ∑ j ∈ range (r i), w i (z i+j) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have lt : j < y i - min (y i) (t i) := mem_range.mp hj
    have a : z i = min (y i) (t i) := rfl
    unfold impose
    exact ite_eq_right (by omega)
  have a := fee_increment (impose b t w) z r
  have c := fee_increment w z r
  rw [eq,extra] at a
  rw [eq] at c
  change _ + fee w z = _ + fee (impose b t w) z
  omega

theorem rates_minorant (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (m : Monotone f) (d : Diminishing f) (ok : ∀ t ∈ l, Exposes (box b) f t) :
    Minorant b l (rates b l) f := by
  induction l with
  | nil =>
    intro x y le _ _
    simpa [rates,fee] using m le
  | cons t l ih =>
    obtain ⟨order,rest⟩ := List.pairwise_cons.mp chain
    have lower := ih rest (fun _ hv => h _ (List.mem_cons_of_mem _ hv))
      (fun _ hv => ok _ (List.mem_cons_of_mem _ hv))
    have steps := lower.impose_step order (h _ List.mem_cons_self) (ok _ List.mem_cons_self) d
    intro x y xy yb below
    have first := fee_path steps (le_inf xy (below t List.mem_cons_self))
      (show y ⊓ t ≤ t from inf_le_right)
    have last := lower (y ⊓ t) y inf_le_left yb (fun v hv => inf_le_right.trans (order v hv))
    have identity := fee_above (rates b l) b t y
    rw [rates]
    omega

/-- No separability hypothesis on the competing price is required. -/
theorem fee_minimum (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b)
    (m : Monotone f) (d : Diminishing f) (ok : ∀ t ∈ l, Exposes (box b) f t)
    (x : I → ℕ) (hx : x ≤ b) :
    f 0 + fee (rates b l) x ≤ f x := by
  have lower := rates_minorant chain h m d ok 0 x (fun _ => Nat.zero_le _) hx
    (fun _ _ _ => Nat.zero_le _)
  have zero : fee (rates b l) 0 = 0 := by simp [fee]
  rwa [zero,add_zero] at lower

end AlgorithmAnalysis.Profile
