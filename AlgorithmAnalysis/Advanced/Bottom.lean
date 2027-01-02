module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! Exact moments of the bottom-k sketch in the ideal continuous uniform
model. Split on the last distinct item's independent hash. The chance it
is at most x is x on the unit interval. -/
namespace AlgorithmAnalysis.Bottom
noncomputable section
open intervalIntegral

/-- Probability of at least k successes in n independent threshold tests. -/
def tail : ℕ → ℕ → ℝ → ℝ
  | _,0,_ => 1
  | 0,_+1,_ => 0
  | n+1,k+1,x => x*tail n k x + (1-x)*tail n (k+1) x

def point (n k : ℕ) (x : ℝ) := tail n k x - tail n (k+1) x

theorem zero (n : ℕ) (x : ℝ) : point (n+1) 0 x = (1-x)*point n 0 x := by
  simp only [point,tail]
  ring

theorem step (n k : ℕ) (x : ℝ) :
    point (n+1) (k+1) x = x*point n k x + (1-x)*point n (k+1) x := by
  simp only [point,tail]
  ring

theorem marked (n k : ℕ) (x : ℝ) :
    ((k:ℝ)+1)*point (n+1) (k+1) x = ((n:ℝ)+1)*x*point n k x := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [point,tail]
  | succ n ih =>
    rw [step (n+1),Nat.cast_succ]
    cases k with
    | zero =>
      rw [zero n,Nat.cast_zero]
      linear_combination (1-x)*ih 0
    | succ k =>
      rw [Nat.cast_succ]
      have h := ih (k+1)
      rw [Nat.cast_succ] at h
      linear_combination x*ih k + (1-x)*h -
        ((n:ℝ)+1)*x*step n k x

/-- The density of the (k+1)-st smallest among n+1 hashes. -/
def density (n k : ℕ) (x : ℝ) := ((n:ℝ)+1)*point n k x

theorem derivative (n k : ℕ) (x : ℝ) :
    HasDerivAt (tail (n+1) (k+1)) (density n k x) x := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simpa [density,point,show tail 1 1 = (fun y => y) by funext y; simp [tail],tail]
        using hasDerivAt_id' x
    | succ k =>
      have e : tail 1 (k+2) = (fun _ => 0) := by funext y; simp [tail]
      rw [e]; simp [density,point,tail]
      exact hasDerivAt_const x 0
  | succ n ih =>
    have b : tail (n+2) (k+1) = fun y => y*tail (n+1) k y + (1-y)*tail (n+1) (k+1) y :=
      by funext y; rw [tail]
    rw [b]
    have h := ((hasDerivAt_id' x).const_sub 1).mul (ih k)
    cases k with
    | zero =>
      have e : tail (n+1) 0 = fun _ => 1 := by funext; rw [tail]
      rw [e]
      convert (((hasDerivAt_id' x).mul (hasDerivAt_const x (1:ℝ))).add h) using 1
      rw [density,zero,density,Nat.cast_succ]
      simp only [point,tail]
      ring
    | succ k =>
      convert (((hasDerivAt_id' x).mul (ih k)).add h) using 1
      simp only [density,Nat.cast_succ]
      have e := step n k x
      unfold point at *
      linear_combination ((n:ℝ)+1)*e

theorem regular (n k : ℕ) : Continuous (density n k) := by
  have cont (n k : ℕ) : Continuous (tail n k) := by
    induction n generalizing k with
    | zero =>
      cases k <;> apply continuous_const
    | succ n ih =>
      cases k with
      | zero => exact continuous_const
      | succ k =>
        exact (continuous_id.mul (ih k)).add ((continuous_const.sub continuous_id).mul (ih (k+1)))
  exact continuous_const.mul ((cont n k).sub (cont n (k+1)))

theorem normal {n k : ℕ} (h : k ≤ n) : (∫ x in (0:ℝ)..1, density n k x) = 1 := by
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => derivative n k x)
    ((regular n k).intervalIntegrable _ _)]
  have l (m j : ℕ) : tail m (j+1) 0 = 0 := by
    induction m <;> simp_all [tail]
  have r (m j : ℕ) (e : j ≤ m) : tail m j 1 = 1 := by
    induction m generalizing j with
    | zero =>
      have : j = 0 := by omega
      subst j; simp [tail]
    | succ m ih =>
      cases j with
      | zero => simp [tail]
      | succ j => simp [tail,ih j (by omega)]
  rw [l,r _ _ (by omega),sub_zero]


/-- d is one less than the retained sample size. -/
def estimate (d : ℕ) (x : ℝ) := d/x

theorem peel (n k : ℕ) {x : ℝ} (p : 0 < x) :
    estimate (k+1) x * density (n+1) (k+1) x = ((n:ℝ)+2)*density n k x := by
  simp only [estimate,density,Nat.cast_succ]
  field_simp
  linear_combination ((n:ℝ)+2)*marked n k x

theorem mean {n k : ℕ} (h : k ≤ n) :
    (∫ x in (0:ℝ)..1, estimate (k+1) x * density (n+1) (k+1) x) = (n:ℝ)+2 := by
  calc
    _ = ∫ x in (0:ℝ)..1, ((n:ℝ)+2)*density n k x := by
      apply integral_congr_uIoo
      intro x hx
      rw [Set.uIoo_of_lt zero_lt_one] at hx
      exact peel n k hx.1
    _ = _ := by rw [integral_const_mul,normal h,mul_one]

theorem second {n k : ℕ} (h : k ≤ n) :
    (∫ x in (0:ℝ)..1, estimate (k+2) x ^ 2 * density (n+2) (k+2) x) =
      ((n:ℝ)+3)*((k:ℝ)+2)/((k:ℝ)+1)*((n:ℝ)+2) := by
  calc
    _ = ∫ x in (0:ℝ)..1, ((n:ℝ)+3)*((k:ℝ)+2)/((k:ℝ)+1)*
        (estimate (k+1) x * density (n+1) (k+1) x) := by
      apply integral_congr_uIoo
      intro x hx
      rw [Set.uIoo_of_lt zero_lt_one] at hx
      dsimp only
      rw [pow_two,mul_assoc,peel (n+1) (k+1) hx.1]
      have p := hx.1
      simp only [estimate,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
      field_simp
      ring
    _ = _ := by rw [integral_const_mul,mean h]

/-- N=n+3 observations, K=k+3 retained. Exact relative variance is
(N-K+1)/(N(K-2)). -/
theorem variance {n k : ℕ} (h : k ≤ n) :
    let m := ∫ x in (0:ℝ)..1, estimate (k+2) x * density (n+2) (k+2) x
    let t := ∫ x in (0:ℝ)..1, estimate (k+2) x ^ 2 * density (n+2) (k+2) x
    (t-m^2)/m^2 = ((n:ℝ)-k+1)/(((n:ℝ)+3)*((k:ℝ)+1)) ∧
      (t-m^2)/m^2 ≤ 1/((k:ℝ)+1) := by
  dsimp only
  rw [second h,mean (Nat.succ_le_succ h),Nat.cast_succ]
  constructor
  · field_simp; ring
  · field_simp
    nlinarith

open MeasureTheory

private theorem shape (n k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, point (n+k) k x = c * x^k * (1-x)^n := by
  induction k with
  | zero =>
    refine ⟨1,one_pos, fun x => ?_⟩
    simp only [Nat.add_zero,pow_zero,one_mul]
    induction n with
    | zero => simp [point,tail]
    | succ n ih => rw [zero,ih,pow_succ,mul_comm]
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨c*((n+k:ℕ)+1 : ℝ)/((k:ℝ)+1), by positivity, fun x => ?_⟩
    rw [← Nat.add_assoc]
    have h := marked (n+k) k x
    rw [e] at h
    field_simp
    linear_combination h

private theorem singular (n : ℕ) :
    ¬ IntervalIntegrable (fun x : ℝ => (1-x)^n / x) volume 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have poly : Continuous (fun x : ℝ => (1-x)^n) :=
      (continuous_const.sub continuous_id).pow _
    apply ih
    refine (h.add (poly.intervalIntegrable 0 1)).congr ?_
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have p := hx.1
    dsimp only
    rw [pow_succ]
    field_simp
    ring

/-- With N = n+k+2 distinct items and K = k+2 retained hashes, the p-th
moment of the unbiased estimator is finite exactly when p < K. -/
theorem moment_iff (n k p : ℕ) :
    IntervalIntegrable (fun x => estimate (k+1) x ^ p * density (n+k+1) (k+1) x)
      volume 0 1 ↔ p ≤ k+1 := by
  obtain ⟨c,hc,e⟩ := shape n (k+1)
  let a := (((k+1:ℕ) : ℝ)^p * (((n+k+1:ℕ) : ℝ)+1) * c)
  constructor
  · intro h
    by_contra! low
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+1+1 ≤ p from low)
    apply singular n
    have poly : Continuous (fun x : ℝ => x^d) := continuous_id.pow d
    refine ((h.mul_continuousOn poly.continuousOn).div_const a).congr ?_
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have pos := hx.1
    dsimp only [density,estimate,a]
    rw [Nat.add_assoc n k, e]
    simp only [pow_add,pow_one,div_pow]
    field_simp
  · intro high
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le high
    have poly : Continuous (fun x : ℝ => a * x^d * (1-x)^n) :=
      (continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _)
    refine (poly.intervalIntegrable 0 1).congr ?_
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have pos := hx.1
    have ex : x^(k+1) = x^p*x^d := by rw [hd,pow_add]
    dsimp only [density,estimate,a]
    rw [Nat.add_assoc n k, e,ex,div_pow]
    field_simp

end

open Finset
variable {α : Type} [LinearOrder α]

def below (s : Finset α) (x : α) := s.filter (· < x)
def keep (k : ℕ) (s : Finset α) := s.filter fun x => (below s x).card < k

theorem size (k : ℕ) (s : Finset α) : (keep k s).card = min k s.card := by
  have sub : keep k s ⊆ s := filter_subset _ _
  apply le_antisymm
  · apply le_min _ (card_le_card sub)
    by_cases e : (keep k s).Nonempty
    · let x := (keep k s).max' e
      have h := (mem_filter.mp ((keep k s).max'_mem e)).2
      have u : keep k s ⊆ insert x (below s x) := by
        intro y hy
        have l : y ≤ x := le_max' _ y hy
        rcases l.eq_or_lt with rfl|r
        · simp
        exact mem_insert_of_mem (mem_filter.mpr ⟨sub hy,r⟩)
      exact (card_le_card u).trans ((card_insert_le _ _).trans h)
    · simp [not_nonempty_iff_eq_empty.mp e]
  by_cases e : (s \ keep k s).Nonempty
  · let x := (s \ keep k s).min' e
    have m := mem_sdiff.mp ((s \ keep k s).min'_mem e)
    have b : k ≤ (below s x).card :=
      le_of_not_gt (fun h => m.2 (mem_filter.mpr ⟨m.1,h⟩))
    have g : below s x ⊆ keep k s := by
      intro i hi
      obtain ⟨l,w⟩ := mem_filter.mp hi
      by_contra q
      exact (not_le.mpr w) (min'_le _ _ (mem_sdiff.mpr ⟨l,q⟩))
    exact (min_le_left _ _).trans (b.trans (card_le_card g))
  have rev : s ⊆ keep k s := fun i hi => by
    by_contra z
    exact e ⟨i,mem_sdiff.mpr ⟨hi,z⟩⟩
  exact (min_le_right _ _).trans (card_le_card rev)

theorem below_iff {i x : α} {s : Finset α} : i ∈ below s x ↔ i ∈ s ∧ i < x := mem_filter
theorem keep_iff {i : α} {s : Finset α} {k : ℕ} : i ∈ keep k s ↔ i ∈ s ∧ (below s i).card < k := mem_filter

theorem restrict (s : Finset α) (x : α) (k : ℕ) :
    below (keep k s) x = keep k (below s x) := by
  ext i
  by_cases b : i<x
  · have e : below (below s x) i = below s i := by
      ext j
      simp only [below_iff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans b⟩,h.2⟩⟩
    simp only [below_iff,keep_iff,e,b,and_true]
  simp [below_iff,keep_iff,b]


theorem small {s : Finset α} {k : ℕ} (h : s.card ≤ k) : keep k s = s :=
  eq_of_subset_of_card_le (filter_subset _ _) (by rw [size,min_eq_right h])

theorem update (s : Finset α) (x : α) (k : ℕ) :
    keep k (insert x (keep k s)) = keep k (insert x s) := by
  ext i
  rw [keep_iff,keep_iff (s:=insert x s)]
  by_cases b : (below s i).card < k
  · have e : below (insert x (keep k s)) i = below (insert x s) i := by
      have v := (restrict s i k).trans (small b.le)
      ext j
      have w := Finset.ext_iff.mp v j
      simp only [below_iff,mem_insert] at w ⊢
      tauto
    simp [e,keep_iff,b]
  have left : k ≤ (below (insert x (keep k s)) i).card := by
    have w := congrArg Finset.card (restrict s i k)
    rw [size,min_eq_left (le_of_not_gt b)] at w
    apply w.ge.trans
    apply card_le_card
    intro j hj
    rw [below_iff] at hj ⊢
    exact ⟨mem_insert_of_mem hj.1,hj.2⟩
  have right : k ≤ (below (insert x s) i).card := by
    apply (le_of_not_gt b).trans
    apply card_le_card
    intro j hj
    rw [below_iff] at hj ⊢
    exact ⟨mem_insert_of_mem hj.1,hj.2⟩
  simp [not_lt.mpr left,not_lt.mpr right]

def scan (k : ℕ) (s : Finset α) (xs : List α) :=
  xs.foldl (fun a x => keep k (insert x a)) s

theorem fold (k : ℕ) (s : Finset α) (xs : List α) :
    scan k (keep k s) xs = keep k (s ∪ xs.toFinset) := by
  induction xs generalizing s with
  | nil => simp [scan]
  | cons x xs ih =>
    change scan k (keep k (insert x (keep k s))) xs = _
    rw [update,ih]
    congr 1
    ext i
    simp

theorem stream (k : ℕ) (xs : List α) :
    scan k ∅ xs = keep k xs.toFinset ∧
      (scan k ∅ xs).card = min k xs.toFinset.card := by
  have u := fold k (∅ : Finset α) xs
  rw [empty_union,small (by simp)] at u
  exact ⟨u,by rw [u,size]⟩

theorem threshold (k : ℕ) (xs : List α) (h : k+1 ≤ xs.toFinset.card)
    (p : (scan (k+1) ∅ xs).Nonempty) (x : α) :
    (scan (k+1) ∅ xs).max' p ≤ x ↔ k+1 ≤ (xs.toFinset.filter (· ≤ x)).card := by
  let s := xs.toFinset
  let a := scan (k+1) ∅ xs
  have e : a = keep (k+1) s := (stream _ _).1
  have d : a.card = k+1 := (stream _ _).2.trans (min_eq_left h)
  constructor
  · intro l
    rw [← d]
    apply card_le_card
    intro i hi
    change i ∈ a at hi
    exact mem_filter.mpr ⟨(keep_iff.mp (e ▸ hi : i ∈ keep (k+1) s)).1,(le_max' _ _ hi).trans l⟩
  · intro g
    by_contra! w
    have m : a.max' p ∈ keep (k+1) s := e ▸ a.max'_mem p
    apply not_le.mpr (keep_iff.mp m).2
    apply g.trans
    apply card_le_card
    intro i hi
    obtain ⟨l,b⟩ := mem_filter.mp hi
    exact below_iff.mpr ⟨l,lt_of_le_of_lt b w⟩

/-- Use the exact count until the sketch fills. -/
noncomputable def predict (d : ℕ) (xs : List ℝ) : ℝ :=
  let s := scan (d+1) ∅ xs
  if h : s.card = d+1 then
    estimate d (s.max' (card_pos.mp (by omega)))
  else s.card

theorem exact_small (d : ℕ) (xs : List ℝ) (h : xs.toFinset.card ≤ d) :
    predict d xs = xs.toFinset.card := by
  have e := (stream (d+1) xs).2.trans (min_eq_right (by omega))
  unfold predict
  dsimp only
  rw [dite_eq_right (by omega),e]

end AlgorithmAnalysis.Bottom
