module
public import AlgorithmAnalysis.Profile.Tests.Box

/-!
# Least marginal prices on a prescribed chain

In each coordinate the entry numbered `r` pays for the step from `r` to
`r+1`. To expose a target, the last required unit in each positive
coordinate must outweigh the sum of all gains still available elsewhere.
Reading a chain backwards imposes exactly those lower bounds.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset

abbrev Rates (I : Type) := I → ℕ → ℕ

variable {I : Type} [Fintype I]

def fee (w : Rates I) (x : I → ℕ) := ∑ i, ∑ r ∈ range (x i), w i r

def Falling (w : Rates I) := ∀ i, Antitone (w i)

variable {w u : Rates I} {t b x : I → ℕ}

theorem fee_mono (w : Rates I) : Monotone (fee w) :=
  fun _ _ le => sum_le_sum fun i _ => sum_le_sum_of_subset (range_mono (le i))

theorem fee_le (h : u ≤ w) (x : I → ℕ) : fee u x ≤ fee w x :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem fee_increment (w : Rates I) (x z : I → ℕ) :
    fee w (x+z) = fee w x + ∑ i, ∑ r ∈ range (z i), w i (x i + r) := by
  simp only [fee,Pi.add_apply,sum_range_add,sum_add_distrib]

theorem Falling.diminishing (h : Falling w) : Diminishing (fee w) := by
  intro x y le z
  rw [fee_increment,fee_increment]
  have e : (∑ i, ∑ r ∈ range (z i), w i (y i + r)) ≤
      ∑ i, ∑ r ∈ range (z i), w i (x i + r) :=
    sum_le_sum fun i _ => sum_le_sum fun _ _ => h i (Nat.add_le_add_right (le i) _)
  omega

variable [DecidableEq I]

/-- Total further reward outside coordinate `i`. -/
def room (b t : I → ℕ) (w : Rates I) (i : I) :=
  ∑ j ∈ univ.erase i, ∑ r ∈ range (b j - t j), w j (t j + r)

theorem room_mono (t b : I → ℕ) (i : I) (h : u ≤ w) : room b t u i ≤ room b t w i :=
  sum_le_sum fun j _ => sum_le_sum fun _ _ => h j _

theorem fee_update (h : t ≤ b) (w : Rates I) (i : I) (pos : 0 < t i) :
    fee w (Function.update b i (t i-1)) + w i (t i-1) = fee w t + room b t w i := by
  have other :
      (∑ j ∈ univ.erase i, ∑ r ∈ range (Function.update b i (t i-1) j), w j r) =
        (∑ j ∈ univ.erase i, ∑ r ∈ range (t j), w j r) + room b t w i := by
    rw [room, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1,← sum_range_add,Nat.add_sub_of_le (h j)]
  unfold fee
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _
    (fun j => ∑ r ∈ range (t j), w j r) (mem_univ i),other,Function.update_self]
  have last := sum_range_succ (w i) (t i-1)
  rw [Nat.sub_add_cancel pos] at last
  omega

theorem fee_exposes_iff (h : t ≤ b) :
    Exposes (box b) (fee w) t ↔ ∀ i, 0 < t i → room b t w i < w i (t i-1) := by
  constructor
  · intro e i pos
    have mem : Function.update b i (t i-1) ∈ box b := by
      apply mem_box.mpr
      intro j
      by_cases hi : j = i
      · subst j; rw [Function.update_self]; exact (Nat.sub_le _ _).trans (h _)
      · rw [Function.update_of_ne hi]
    have eq := fee_update h w i pos
    by_contra! no
    have bad := e _ mem (by omega) i
    rw [Function.update_self] at bad
    exact (Nat.sub_lt pos Nat.zero_lt_one).not_ge bad
  · intro cond y hy le i
    by_contra! miss
    have cmp : y ≤ Function.update b i (t i-1) := by
      intro j
      by_cases hi : j = i
      · subst j; rw [Function.update_self]; exact Nat.le_sub_one_of_lt miss
      · rw [Function.update_of_ne hi]; exact mem_box.mp hy _
    have pos : 0 < t i := Nat.zero_lt_of_lt miss
    have := fee_update h w i pos
    have := cond i pos
    have := le.trans (fee_mono w cmp)
    omega

/-- Impose the lower bound at the target on every earlier marginal. -/
def impose (b t : I → ℕ) (w : Rates I) : Rates I := fun i r =>
  if r < t i then max (w i r) (room b t w i + 1) else w i r

def rates (b : I → ℕ) : List (I → ℕ) → Rates I
  | t::ts => impose b t (rates b ts)
  | [] => 0

theorem le_impose (b t : I → ℕ) (w : Rates I) : w ≤ impose b t w := by
  intro i r
  simp only [impose]
  split <;> omega

theorem room_impose (h : t ≤ x) (b : I → ℕ) (w : Rates I) (i : I) :
    room b x (impose b t w) i = room b x w i := by
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  exact ite_eq_right (Nat.not_lt.mpr ((h j).trans (Nat.le_add_right _ r)))

theorem impose_falling (b t : I → ℕ) (h : Falling w) : Falling (impose b t w) := by
  intro i r s le
  have := h i le
  simp only [impose]
  split_ifs <;> omega

theorem rates_falling (b : I → ℕ) (l : List (I → ℕ)) : Falling (rates b l) := by
  induction l with
  | nil => exact fun _ _ _ _ => le_rfl
  | cons t l ih => exact impose_falling _ _ ih

theorem impose_exposes (h : t ≤ b) (w : Rates I) :
    Exposes (box b) (fee (impose b t w)) t := by
  rw [fee_exposes_iff h]
  intro i pos
  rw [room_impose le_rfl]
  simp only [impose]
  split <;> omega

theorem impose_keeps (h : t ≤ x) (xb : x ≤ b) (e : Exposes (box b) (fee w) x) :
    Exposes (box b) (fee (impose b t w)) x := by
  rw [fee_exposes_iff xb] at e ⊢
  intro i pos
  rw [room_impose h]
  exact (e _ pos).trans_le (le_impose _ _ _ _ _)

theorem rates_expose {l : List (I → ℕ)} (chain : l.Pairwise (· ≤ ·))
    (h : ∀ t ∈ l, t ≤ b) : ∀ t ∈ l, Exposes (box b) (fee (rates b l)) t := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp chain
    intro x hx
    have xb := h x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact impose_exposes xb _
    · exact impose_keeps (head _ mem) xb
        (ih rest (fun _ m => h _ (List.mem_cons_of_mem _ m)) _ mem)

/-- Every admissible marginal table dominates the backwards construction.
This lower bound does not need the list to be sorted. -/
theorem rates_le (l : List (I → ℕ)) (h : ∀ t ∈ l, t ≤ b)
    (fall : Falling w) (ok : ∀ t ∈ l, Exposes (box b) (fee w) t) :
    rates b l ≤ w := by
  induction l with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons t l ih =>
    have sub := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
      (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    have cond := (fee_exposes_iff (h t List.mem_cons_self)).mp (ok _ List.mem_cons_self)
    intro i r
    rw [rates,impose]
    split
    · next lt =>
      exact max_le (sub _ _) ((Nat.succ_le_succ (room_mono _ _ _ sub)).trans
        ((cond i (by omega)).trans_le (fall i (show r ≤ t i - 1 by omega))))
    · exact sub _ _

theorem rates_least {l : List (I → ℕ)} (chain : l.Pairwise (· ≤ ·)) (h : ∀ t ∈ l, t ≤ b) :
    IsLeast {w | Falling w ∧ ∀ t ∈ l, Exposes (box b) (fee w) t} (rates b l) :=
  ⟨⟨rates_falling _ _,rates_expose chain h⟩,fun _ m => rates_le _ h m.1 m.2⟩

end AlgorithmAnalysis.Profile
