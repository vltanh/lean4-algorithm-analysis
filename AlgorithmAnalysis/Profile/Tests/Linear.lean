module
public import AlgorithmAnalysis.Profile.Tests.Capped
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Adequate linear prices on boxes of event counts

A constant unit price cannot detect every tradeoff. The criterion below
covers finite boxes with arbitrary zero caps and the empty index type.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b x : I → ℕ} {i j : I} {k : ℕ}

def box (b : I → ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset (fun i => range (b i + 1))

@[simp] theorem mem_box : x ∈ box b ↔ x ≤ b := by
  simp [box, Fintype.mem_piFinset, Pi.le_def]

def LinearPrice (f : (I → ℕ) → ℕ) := ∃ w, f = price w

omit [DecidableEq I] in
theorem LinearPrice.mono {f : (I → ℕ) → ℕ} (h : LinearPrice f) : Monotone f := by
  obtain ⟨w,rfl⟩ := h
  exact price_mono _

theorem price_single (w y : I → ℕ) (i : I) :
    price w (y + Pi.single i 1) = price w y + w i := by
  simp [price,Pi.single_apply,Nat.mul_add,Finset.sum_add_distrib,mul_ite]

/-- Moving one unit from a positive component to a different unsaturated
component must strictly decrease a price that exposes the original point. -/
theorem price_exchange {w : I → ℕ} (h : x ≤ b) (e : Exposes (box b) (price w) x)
    (ne : i ≠ j) (a : 0 < x i) (r : x j < b j) : w j < w i := by
  let y := Function.update x i (x i - 1)
  have split : y + Pi.single i 1 = x := by
    ext k
    by_cases ki : k = i
    · subst k; simp [y, Nat.sub_add_cancel a]
    · simp [y, ki]
  have smaller : y ≤ x := by
    intro k
    by_cases ki : k = i
    · simp [y,ki]
    · simp [y,ki]
  have inside : y + Pi.single j 1 ∈ box b := by
    apply mem_box.mpr
    intro k
    by_cases e : k = j
    · subst k
      simpa [y,ne.symm] using r
    · simpa [Pi.single_apply,e] using (smaller.trans h k)
  by_contra! le
  have failure : x i ≤ (y + Pi.single j 1 : I → ℕ) i := e _ inside (by
    calc
      price w x = price w y + w i := split ▸ price_single w y i
      _ ≤ price w y + w j := Nat.add_le_add_left le _
      _ = _ := (price_single w y j).symm) i
  simp [ne,y] at failure
  omega

/-- An interior coordinate consumes the only free priority level. -/
theorem one_interior {w : I → ℕ} (h : x ≤ b) (e : Exposes (box b) (price w) x)
    (a : 0 < x i) (c : x i < b i) (d : 0 < x j) (f : x j < b j) : i = j := by
  by_contra ne
  exact (price_exchange h e ne a f).not_ge (price_exchange h e (Ne.symm ne) d c).le

def axisWeight (i : I) (m : ℕ) (S : Finset I) : I → ℕ := fun j =>
  (if j = i then 1 else 0) + if j ∈ S then m+1 else 0

theorem axis_price (i : I) (m : ℕ) (S : Finset I) (x : I → ℕ) :
    price (axisWeight i m S) x = x i + (m+1) * ∑ j ∈ S, x j := by
  simp [price,axisWeight,Nat.add_mul,ite_mul,sum_add_distrib,sum_ite_mem,mul_sum]

theorem axis_exposes (b : I → ℕ) (i : I) (S : Finset I) (x : I → ℕ)
    (full : ∀ j ∈ S, x j = b j) (sparse : ∀ j, j ≠ i → 0 < x j → j ∈ S) :
    Exposes (box b) (price (axisWeight i (b i) S)) x := by
  intro y hy e
  rw [mem_box] at hy
  rw [axis_price,axis_price] at e
  have per (j) (hj : j ∈ S) : y j ≤ x j := (hy j).trans_eq (full _ hj).symm
  have total : ∑ j ∈ S, y j = ∑ j ∈ S, x j := by
    apply le_antisymm (sum_le_sum per)
    by_contra! lt
    have gap := Nat.mul_le_mul_left (b i+1) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at gap
    have yi : y i ≤ b i := hy i
    omega
  rw [total] at e
  intro j
  by_cases ji : j = i
  · exact ji ▸ Nat.le_of_add_le_add_right e
  by_cases pos : 0 < x j
  · exact ((sum_eq_sum_iff_of_le per).mp total _ (sparse j ji pos)).ge
  · exact le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)

/-- A single point is observable by a linear score exactly when it has
at most one coordinate strictly between its two boundary values. -/
theorem linear_point (h : x ≤ b) :
    (∃ w, Exposes (box b) (price w) x) ↔
      ∀ i j, 0 < x i → x i < b i → 0 < x j → x j < b j → i = j := by
  refine ⟨fun ⟨_,e⟩ _ _ => one_interior h e, ?_⟩
  intro lone
  by_cases ne : Nonempty I
  · obtain ⟨i,hi⟩ : ∃ i : I, ∀ j, 0 < x j → x j < b j → j = i := by
      by_cases has : ∃ i, 0 < x i ∧ x i < b i
      · obtain ⟨i,p,q⟩ := has
        exact ⟨i,fun j a c => lone _ _ a c p q⟩
      push Not at has
      exact ⟨ne.some,fun j a c => ((has _ a).not_gt c).elim⟩
    refine ⟨_,axis_exposes b i (univ.filter fun j => j ≠ i ∧ 0 < x j) x ?_ ?_⟩
    · intro j hj
      obtain ⟨ji,p⟩ := (mem_filter.mp hj).2
      exact le_antisymm (h j) (le_of_not_gt fun lt => ji (hi j p lt))
    · exact fun j ji p => mem_filter.mpr ⟨mem_univ _,ji,p⟩
  · exact ⟨0,fun _ _ _ i => (ne ⟨i⟩).elim⟩

theorem tiers_on_bits (b : I → ℕ) (small : ∀ i, b i ≤ 1)
    (l : List (I → ℕ)) : ∃ w, ∀ x ∈ box b, price w x = tiers l x := by
  induction l with
  | nil => exact ⟨0,by simp [price, tiers]⟩
  | cons t l ih =>
    obtain ⟨w,eq⟩ := ih
    refine ⟨fun i => (if t i = 0 then 0 else span l+1) + w i, fun v hv => ?_⟩
    rw [tiers,← eq _ hv]
    simp only [price,cap,Nat.add_mul,sum_add_distrib,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    have le : v i ≤ 1 := ((mem_box.mp hv) i).trans (small i)
    by_cases e : t i = 0
    · simp [e]
    by_cases z : v i = 0
    · simp [z]
    have one : v i = 1 := by omega
    simp [e,one,min_eq_right (show 1 ≤ t i by omega)]

theorem linear_bits (small : ∀ i, b i ≤ 1) :
    Supports (box b) LinearPrice k ↔ WidthLE (box b) k := by
  refine supports_iff (fun _ h => h.mono) ?_
  intro S sub line
  obtain ⟨l,_,_,sep⟩ := chain_price S line
  obtain ⟨w,eq⟩ := tiers_on_bits b small l
  refine ⟨_,⟨w,rfl⟩,fun x hx y hy p => sep _ hx _ ?_⟩
  rwa [← eq _ (sub hx), ← eq _ hy]

def bits (b : I → ℕ) := univ.filter fun j => b j = 1

def layer (i : I) (S : Finset I) : I → ℕ := fun j => if j = i ∨ j ∈ S then 1 else 0

theorem layer_mem {S : Finset I} (hi : 2 ≤ b i) (s : S ⊆ bits b) :
    layer i S ∈ box b := by
  rw [mem_box]
  intro j
  simp only [layer]
  split
  next h =>
    rcases h with rfl | hj
    · exact Nat.le_trans (by decide : 1 ≤ 2) hi
    · exact ((mem_filter.mp (s hj)).2 : b j = 1).ge
  exact Nat.zero_le _

/-- Interior points on different Boolean slices cannot share a price.
Comparing prices with the long coordinate recovers the entire slice. -/
theorem recover_slice {w : I → ℕ} {S : Finset I} (hi : 2 ≤ b i)
    (s : S ⊆ bits b) (e : Exposes (box b) (price w) (layer i S)) :
    (bits b).filter (fun j => w i < w j) = S := by
  have inBox := mem_box.mp (layer_mem hi s)
  have one : layer i S i = 1 := by simp [layer]
  ext j
  constructor
  · intro p
    obtain ⟨hj,gt⟩ := mem_filter.mp p
    have bj : b j = 1 := (mem_filter.mp hj).2
    have ne : i ≠ j := by rintro rfl; omega
    by_contra miss
    have zero : layer i S j = 0 := by simp [layer, ne.symm, miss]
    exact gt.not_ge (price_exchange inBox e ne (by rw [one]; decide)
      (by rw [zero,bj]; decide)).le
  · intro p
    have bj : b j = 1 := (mem_filter.mp (s p)).2
    have ne : j ≠ i := by rintro rfl; omega
    exact mem_filter.mpr ⟨s p, price_exchange inBox e ne (by simp [layer,p])
      (by rw [one]; omega)⟩

theorem linear_long_lower (hi : 2 ≤ b i) (adequate : Supports (box b) LinearPrice k) :
    (∀ j, j ≠ i → b j ≤ 1) ∧ 2 ^ (bits b).card ≤ k := by
  classical
  obtain ⟨F,h,ok⟩ := adequate
  have seen := (adequate_iff (fun t => LinearPrice.mono (h t))).mp ok
  choose w eq using h
  constructor
  · intro j ne
    by_contra! hj
    let z := layer i {j}
    have mem : z ∈ box b := by
      rw [mem_box]
      intro u
      simp only [z,layer,mem_singleton]
      split
      next p => rcases p with rfl|rfl <;> omega
      exact Nat.zero_le _
    obtain ⟨t,e⟩ := seen z mem
    rw [eq t] at e
    exact ne (one_interior (mem_box.mp mem) e
      (i := j) (j := i) (by simp [z,layer]) (by simpa [z,layer] using hj)
      (by simp [z,layer]) (by simp [z,layer]; omega))
  · rw [← card_powerset, ← Fintype.card_fin k, ← card_univ]
    apply card_le_card_of_surjOn (fun t => (bits b).filter (fun j => w t i < w t j))
    intro S hs
    have s := mem_powerset.mp hs
    obtain ⟨t,e⟩ := seen _ (layer_mem hi s)
    rw [eq t] at e
    exact ⟨t,mem_univ _,recover_slice hi s e⟩

theorem linear_long_upper (small : ∀ j, j ≠ i → b j ≤ 1)
    (size : 2 ^ (bits b).card ≤ k) : Supports (box b) LinearPrice k := by
  classical
  have enough : Fintype.card ↥((bits b).powerset) ≤ Fintype.card (Fin k) := by
    simpa only [Fintype.card_coe,card_powerset,Fintype.card_fin] using size
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le enough
  have : Nonempty ↥((bits b).powerset) := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let decode := Function.invFun (index : ↥((bits b).powerset) → Fin k)
  let F t := price (axisWeight i (b i) (decode t).val)
  refine ⟨F, fun _ => ⟨_,rfl⟩,(adequate_iff fun _ => price_mono _).mpr ?_⟩
  intro x hx
  let S : Finset I := (bits b).filter (fun j => 0 < x j)
  let slot : ↥((bits b).powerset) := ⟨S,mem_powerset.mpr (filter_subset _ _)⟩
  have recov : decode (index slot) = slot := Function.leftInverse_invFun index.injective slot
  refine ⟨index slot, ?_⟩
  simp only [recov,slot]
  apply axis_exposes
  · intro j hj
    obtain ⟨mem,pos⟩ := mem_filter.mp hj
    have one : b j = 1 := (mem_filter.mp mem).2
    have le : x j ≤ b j := mem_box.mp hx j
    omega
  · intro j ne pos
    have le : x j ≤ b j := mem_box.mp hx j
    have := small j ne
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,pos⟩

/-- If one side has an interior level, all the others must be binary or
constant. The optimal budget then equals the number of Boolean patterns. -/
theorem linear_long (hi : 2 ≤ b i) :
    Supports (box b) LinearPrice k ↔ (∀ j, j ≠ i → b j ≤ 1) ∧ 2 ^ (bits b).card ≤ k :=
  ⟨linear_long_lower hi,fun h => linear_long_upper h.1 h.2⟩

theorem linear_box (b : I → ℕ) (k : ℕ) :
    Supports (box b) LinearPrice k ↔
      ((∀ i, b i ≤ 1) ∧ WidthLE (box b) k) ∨
      ∃ i, 2 ≤ b i ∧ (∀ j, j ≠ i → b j ≤ 1) ∧ 2 ^ (bits b).card ≤ k := by
  constructor
  · intro h
    by_cases small : ∀ i, b i ≤ 1
    · exact .inl ⟨small, (linear_bits small).mp h⟩
    push Not at small
    obtain ⟨i,hi⟩ := small
    exact .inr ⟨i,hi,(linear_long hi).mp h⟩
  · rintro (⟨small,w⟩|⟨i,hi,h⟩)
    · exact (linear_bits small).mpr w
    · exact (linear_long hi).mpr h

end AlgorithmAnalysis.Profile
