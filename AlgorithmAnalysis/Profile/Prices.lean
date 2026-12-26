module
public import AlgorithmAnalysis.Profile.Probes

/-!
# Integer prices for joint event counts

Capping the contribution of each event at a target yields a bounded digit.
Read the digits in order of increasing targets, giving earlier digits higher
significance. Each such price has decreasing increments and separates every
target on its chain from all vectors failing that target.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I]

def price (w x : I → ℕ) := ∑ i, w i * x i

theorem price_mono (w : I → ℕ) : Monotone (price w) :=
  fun _ _ h => sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

def cap (t x : I → ℕ) := ∑ i, min (t i) (x i)

theorem cap_mono (t : I → ℕ) : Monotone (cap t) :=
  fun _ _ h => sum_le_sum fun i _ => min_le_min_left _ (h i)

theorem cap_le (t x : I → ℕ) : cap t x ≤ cap t t :=
  sum_le_sum fun _ _ => by simp

theorem cap_eq {t x : I → ℕ} : cap t x = cap t t ↔ t ≤ x := by
  have a : ∀ i ∈ (univ : Finset I), min (t i) (x i) ≤ min (t i) (t i) :=
    fun _ _ => by simp
  unfold cap
  rw [sum_eq_sum_iff_of_le a]
  simp [Pi.le_def]

def span : List (I → ℕ) → ℕ
  | [] => 0
  | t::l => cap t t * (span l + 1) + span l

def tiers : List (I → ℕ) → (I → ℕ) → ℕ
  | [], _ => 0
  | t::l, x => cap t x * (span l + 1) + tiers l x

theorem tiers_le (l : List (I → ℕ)) (x : I → ℕ) : tiers l x ≤ span l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cap_le t x)) ih

theorem tiers_mono (l : List (I → ℕ)) : Monotone (tiers l) := by
  intro x y le
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cap_mono t le)) ih

/-- The increase from the same nonnegative increment cannot be larger
at a larger initial vector. This inequality uses no subtraction. -/
def Diminishing (f : (I → ℕ) → ℕ) :=
  ∀ x y, x ≤ y → ∀ z, f (y + z) + f x ≤ f (x + z) + f y

theorem cap_diminishing (t : I → ℕ) : Diminishing (cap t) := by
  intro x y h z
  unfold cap
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  have xy : x i ≤ y i := h i
  omega

theorem tiers_diminishing (l : List (I → ℕ)) : Diminishing (tiers l) := by
  intro x y h z
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    have capBound := Nat.mul_le_mul_right (span l+1) (cap_diminishing t x y h z)
    rw [Nat.add_mul, Nat.add_mul] at capBound
    simp only [tiers]
    omega

theorem tiers_head {l : List (I → ℕ)} {t x y : I → ℕ}
    (tx : t ≤ x) (h : tiers (t::l) x ≤ tiers (t::l) y) :
    t ≤ y ∧ tiers l x ≤ tiers l y := by
  rw [tiers,tiers,cap_eq.mpr tx] at h
  have eq : cap t y = cap t t := by
    apply (cap_le _ _).antisymm
    by_contra! lt
    have gap := Nat.mul_le_mul_right (span l+1) (show cap t y + 1 ≤ cap t t from lt)
    rw [Nat.add_mul, one_mul] at gap
    have := tiers_le l y
    omega
  rw [eq] at h
  exact ⟨cap_eq.mp eq,Nat.le_of_add_le_add_left h⟩

/-- Each chain can use one price, even against arbitrary competitors
outside the finite set from which the targets were chosen. -/
theorem chain_price (A : Finset (I → ℕ)) (line : Line A) :
    ∃ l, l.length = A.card ∧ (∀ t ∈ l, t ∈ A) ∧
      ∀ x ∈ A, ∀ y, tiers l x ≤ tiers l y → x ≤ y := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨[],by simp⟩
    obtain ⟨t,ht,low⟩ := exists_minimal ne
    have first (x) (hx : x ∈ A) : t ≤ x :=
      (line t ht x hx).elim id (low hx)
    obtain ⟨l,len,mem,sep⟩ := ih (A.erase t) (erase_ssubset ht)
      (fun x h y k => line _ (mem_of_mem_erase h) _ (mem_of_mem_erase k))
    refine ⟨t::l, by rw [List.length_cons,len,card_erase_add_one ht], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact ht
      · exact mem_of_mem_erase (mem _ e)
    intro x hx y le
    obtain ⟨ty,lxy⟩ := tiers_head (first _ hx) le
    by_cases e : x = t
    · exact e.trans_le ty
    · exact sep _ (mem_erase.mpr ⟨e,hx⟩) _ lxy

def Tiered (f : (I → ℕ) → ℕ) := ∃ l, f = tiers l

theorem tiered_probes (U : Finset (I → ℕ)) (k : ℕ) :
    Supports U Tiered k ↔ WidthLE U k := by
  refine supports_iff ?_ ?_
  · rintro _ ⟨l,rfl⟩
    exact tiers_mono l
  · intro S _ line
    obtain ⟨l,_,_,sep⟩ := chain_price S line
    exact ⟨_, ⟨l,rfl⟩,fun x hx y _ => sep x hx y⟩

theorem diminishing_probes (U : Finset (I → ℕ)) (k : ℕ) :
    Supports U (fun f => Monotone f ∧ Diminishing f) k ↔ WidthLE U k := by
  refine supports_iff (fun _ h => h.1) ?_
  intro S _ line
  obtain ⟨l,_,_,sep⟩ := chain_price S line
  exact ⟨_, ⟨tiers_mono l, tiers_diminishing l⟩,fun x hx y _ => sep x hx y⟩

end AlgorithmAnalysis.Profile
