module
public import AlgorithmAnalysis.Profile.Prices.Capacity
public import AlgorithmAnalysis.Profile.Prices.Compile
public import AlgorithmAnalysis.Profile.Prices.Digits
public import Mathlib.Data.Nat.Log

/-!
# Test count versus integer range

On a Boolean grid, every distinct positive target assigned to a test
at least doubles the necessary range. Even an unrestricted number of tests
cannot reduce the largest fee below the rank of the top. At the width
budget the test exposing the top must expose a middle point as well.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b : I → ℕ} {r k : ℕ}

theorem limited_width (b : I → ℕ) (k : ℕ) :
    Supports (box b) (Limited b (2 ^ total b - 1)) k ↔ (middle b).card ≤ k := by
  constructor
  · rintro ⟨F,props,ok⟩
    exact (box_width _ _).mp (ok.width fun i => (props i).1)
  · intro size
    obtain ⟨F,m,h⟩ := (diminishing_count b k).mpr size
    obtain ⟨C,cert,all⟩ := h.partition fun i => (m i).1
    apply (limited_iff ..).mpr
    refine ⟨C,?_,fun x hx => all x (mem_box.mpr hx)⟩
    intro i
    obtain ⟨pair,per⟩ := cert i
    have inside := fun x hx => mem_box.mp (per x hx).1
    exact ⟨pair,inside,Nat.le_sub_one_of_lt (fee_bits pair inside)⟩

theorem digits_test (small : ∀ i, b i ≤ 1) (f : (I → ℕ) → ℕ) (h : Limited b r f)
    (l : List (I → ℕ)) (order : l.Pairwise (· ≤ ·))
    (inside : ∀ x ∈ l, x ≤ b) (ok : ∀ x ∈ l, Exposes (box b) f x) :
    digits 0 l ≤ r + 1 := by
  have lb := fee_minimum order inside h.1 h.2.1 ok b le_rfl
  have eq := bits_digits order inside (p := 0) (fun _ _ _ => Nat.zero_le _) small
  rw [← eq]
  have := h.2.2
  omega

omit [DecidableEq I] in
theorem digits_length {p : I → ℕ} {l : List (I → ℕ)} (ord : l.Pairwise (· ≤ ·))
    (diff : l.Nodup) (low : ∀ t ∈ l, p ≤ t ∧ p ≠ t) :
    2 ^ l.length ≤ digits p l := by
  induction l generalizing p with
  | nil => exact le_rfl
  | cons t l ih =>
    obtain ⟨le,ne⟩ := low t List.mem_cons_self
    have lt := (total_mono le).lt_of_ne fun e => ne (eq_of_total_eq le e)
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨no,rest⟩ := List.nodup_cons.mp diff
    rw [List.length_cons,pow_succ',digits]
    refine Nat.mul_le_mul (by omega) (ih tail rest (fun x hx => ⟨above _ hx,?_⟩))
    rintro rfl
    exact no hx

theorem exposed_bound (small : ∀ i, b i ≤ 1)
    {f : (I → ℕ) → ℕ} (h : Limited b r f) {A : Finset (I → ℕ)}
    (inside : ∀ x ∈ A, x ≤ b) (ok : ∀ x ∈ A, Exposes (box b) f x) (ne : 0 ∉ A) :
    A.card ≤ Nat.log 2 (r+1) := by
  have line : Line A := by
    intro x hx y hy
    exact (le_total (f x) (f y)).imp (ok x hx _ (mem_box.mpr (inside _ hy)))
      (ok y hy _ (mem_box.mpr (inside _ hx)))
  obtain ⟨l,ord,keys⟩ := line.list
  have mem (x) : x ∈ l.dedup ↔ x ∈ A := List.mem_dedup.trans (keys _)
  have same : A = l.dedup.toFinset := by ext x; rw [List.mem_toFinset,mem]
  have order := ord.sublist (List.dedup_sublist l)
  have bound := digits_test small _ h _ order (fun _ hx => inside _ ((mem _).mp hx))
    (fun _ hx => ok _ ((mem _).mp hx))
  have len := digits_length (p := 0) order (List.nodup_dedup l) (fun t ht =>
    ⟨fun _ => Nat.zero_le _,fun e => ne (e.symm ▸ (mem _).mp ht)⟩)
  rw [same,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  exact Nat.le_log_of_pow_le (by decide) (len.trans bound)

theorem bits_card (small : ∀ i, b i ≤ 1) : (box b).card = 2 ^ total b := by
  unfold box total
  rw [Fintype.card_piFinset,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (small i) with h|h <;> simp [h]

/-- Each nonzero point must be exposed, and a price bounded by `r`
can expose at most `floor(log₂(r+1))` nonzero Boolean vectors. -/
theorem count_range (small : ∀ i, b i ≤ 1) (h : Supports (box b) (Limited b r) k) :
    2 ^ total b ≤ 1 + k * Nat.log 2 (r+1) := by
  classical
  obtain ⟨F,m,h⟩ := h
  have every := (adequate_iff (fun i => (m i).1)).mp h
  let A (i : Fin k) := ((box b).erase 0).filter (fun x => Exposes (box b) (F i) x)
  have cover : (box b).erase 0 ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨i,ex⟩ := every x (mem_of_mem_erase hx)
    exact mem_biUnion.mpr ⟨_,mem_univ i,mem_filter.mpr ⟨hx,ex⟩⟩
  have per (i) : (A i).card ≤ Nat.log 2 (r+1) := by
    apply exposed_bound small (m i)
    · exact fun _ hx => mem_box.mp (mem_of_mem_erase (mem_filter.mp hx).1)
    · exact fun _ hx => (mem_filter.mp hx).2
    · simp [A]
  have bound := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun i _ => per i)))
  rw [← bits_card small,← card_erase_add_one (show (0 : I → ℕ) ∈ box b from
    mem_box.mpr (fun _ => Nat.zero_le _))]
  simpa [add_comm] using Nat.add_le_add_right bound 1

theorem Adequate.meets {P : Type} [PartialOrder P] {U D : Finset P} {F : Fin k → P → ℕ}
    (ok : Adequate U F) (m : ∀ i, Monotone (F i)) (sub : D ⊆ U) (thin : Thin D)
    (size : D.card = k) (j : Fin k) : ∃ x ∈ D, Exposes U (F j) x := by
  classical
  have ex := (adequate_iff m).mp ok
  let tag (x : ↥D) := (ex x.val (sub x.property)).choose
  have chosen (x : ↥D) : Exposes U (F (tag x)) x.val :=
    (ex x.val (sub x.property)).choose_spec
  have inj : Function.Injective tag := by
    intro x y e
    have a := chosen x
    rw [e] at a
    rcases le_total (F (tag y) x.val) (F (tag y) y.val) with le|le
    · exact Subtype.ext (thin _ x.property _ y.property (a _ (sub y.property) le))
    · exact Subtype.ext (thin _ y.property _ x.property ((chosen y) _ (sub x.property) le)).symm
  have onto := (Fintype.bijective_iff_injective_and_card tag).mpr
    ⟨inj,by simp [size]⟩
  obtain ⟨x,rfl⟩ := onto.2 j
  exact ⟨_,x.property,chosen x⟩

theorem width_range (small : ∀ i, b i ≤ 1)
    (h : Supports (box b) (Limited b r) (middle b).card) :
    (total b / 2 + 1) * (total b - total b / 2 + 1) ≤ r + 1 := by
  obtain ⟨F,m,ok⟩ := h
  have mono := fun i => (m i).1
  obtain ⟨j,top⟩ := (adequate_iff mono).mp ok b (mem_box.mpr le_rfl)
  obtain ⟨x,hx,ex⟩ := ok.meets mono (filter_subset _ _) (middle_thin b) rfl j
  obtain ⟨mem,rank⟩ := mem_filter.mp hx
  have xb := mem_box.mp mem
  have bound := digits_test small _ (m j) [x,b] (by simp [xb]) (by simp [xb])
    (by simp [ex,top])
  simpa [digits,rank,show total (0 : I → ℕ) = 0 by simp [total]] using bound

end AlgorithmAnalysis.Profile
