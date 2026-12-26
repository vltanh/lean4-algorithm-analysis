module
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Exact augmentation of the first k layers in an ordered simple graph.
The vertices are numbered in scan order. A row contains the earlier neighbours.
Layer numbers in this file are zero based. -/
namespace AlgorithmAnalysis.Repair
open Finset
abbrev Rows := ℕ → Finset ℕ
abbrev Edge := Sigma (fun _ : ℕ => ℕ)
def before (B : Rows) (j i : ℕ) := (B j ∩ range i).card
def simple (n : ℕ) (B : Rows) := ∀ j < n, B j ⊆ range j
structure MA (n : ℕ) (B : Rows) : Prop where
  valid : simple n B
  best : ∀ i j, i < j → j < n → before B j i ≤ (B i).card

def keep (B : Rows) (k : ℕ) : Rows := fun j => (B j).filter fun i => before B j i < k
def edges (n : ℕ) (B : Rows) : Finset Edge := (range n).sigma B
def cross (n : ℕ) (B : Rows) (f : ℕ → Bool) : Finset Edge :=
  (range n).sigma fun j => (B j).filter fun i => f i ≠ f j
def splits (n : ℕ) (f : ℕ → Bool) := ∃ j < n, f j ≠ f 0
def mincut (n k : ℕ) (B : Rows) :=
  (∀ f, splits n f → k ≤ (cross n B f).card) ∧
  ∃ f, splits n f ∧ (cross n B f).card = k

/-- A repair retains the entire prefix, adds only input edges and creates
no spurious small cut. Equality is equality of edge sets. -/
structure Fixes (n k : ℕ) (B A : Rows) : Prop where
  lower : ∀ j < n, keep B k j ⊆ A j
  upper : ∀ j < n, A j ⊆ B j
  exactCut : ∀ f, (cross n A f).card ≤ k → cross n A f = cross n B f

variable {n k i j : ℕ} {B A : Rows}

theorem prev_step (B : Rows) (j i : ℕ) : before B j (i+1) =
    if i ∈ B j then before B j i + 1 else before B j i := by
  unfold before
  rw [range_add_one]
  by_cases h : i ∈ B j
  · rw [ite_eq_left h,inter_insert_of_mem h,card_insert_of_notMem (by simp)]
  rw [ite_eq_right h,inter_insert_of_notMem h]

theorem prev_le (B : Rows) (j i : ℕ) : before B j i ≤ i :=
  (card_le_card inter_subset_right).trans_eq (card_range i)

/-- If level r has no bichromatic edge then at every time t all remaining
vertices already above that level have the same color. -/
theorem active (M : MA n B) (r : ℕ) (f : ℕ → Bool)
    (h : ∀ j < n, ∀ i ∈ B j, before B j i = r → f i = f j)
    (t : ℕ) : ∃ c, ∀ j < n, t ≤ j → r < before B j t → f j = c := by
  induction t with
  | zero => exact ⟨false,fun j _ _ hj => (Nat.not_lt_zero r (by simp [before] at hj)).elim⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨f t, fun j hj tj high => ?_⟩
    by_cases old : r < before B j t
    · have ht := old.trans_le (M.best t j tj hj)
      have st : before B t t = (B t).card := by
        rw [before,inter_eq_left.mpr (M.valid t (by omega))]
      exact (hc j hj (by omega) old).trans (hc t (by omega) le_rfl (by rwa [st])).symm
    rw [prev_step] at high
    split at high
    next e => exact (h j hj t e (by omega)).symm
    next => omega

theorem omitted (M : MA n B) (f : ℕ → Bool) (hj : j < n) (e : i ∈ B j)
    (ne : f i ≠ f j) (hr : k < before B j i) :
    ∃ y < n, ∃ x ∈ B y, before B y x = k ∧ f x ≠ f y := by
  by_contra! no
  have ij := mem_range.mp (M.valid j hj e)
  obtain ⟨c,hc⟩ := active M k f no i
  have h := hr.trans_le (M.best i j ij hj)
  have st : before B i i = (B i).card := by rw [before,inter_eq_left.mpr (M.valid i (by omega))]
  exact ne ((hc i (by omega) le_rfl (by rwa [st])).trans (hc j hj ij.le hr).symm)

theorem sufficient (M : MA n B) (k : ℕ) : Fixes n k B (keep B (k+1)) := by
  refine ⟨fun j _ i hi => ?_,fun j _ => filter_subset _ _,fun f small => ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hi).1,Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
  ext ⟨j,i⟩
  simp only [cross,keep,mem_sigma,mem_range,mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.1.1,h.2.2⟩,?_⟩
  rintro ⟨hj,e,ne⟩
  refine ⟨hj,⟨e,?_⟩,ne⟩
  by_contra h
  let rank := fun a : Edge => before B a.1 a.2
  have sub : range (k+1) ⊆ (cross n (keep B (k+1)) f).image rank := by
    intro b hb
    have l := mem_range.mp hb
    obtain ⟨y,hy,x,ex,rx,d⟩ := omitted M f hj e ne (show b < before B j i by omega)
    exact mem_image.mpr ⟨⟨y,x⟩,mem_sigma.mpr ⟨mem_range.mpr hy,mem_filter.mpr
      ⟨mem_filter.mpr ⟨ex,rx ▸ l⟩,d⟩⟩,rx⟩
  have ub := (card_le_card sub).trans (card_image_le.trans small)
  rw [card_range] at ub
  omega

theorem growth (M : MA n B) (j : ℕ) (hj : j < n) (k : ℕ) :
    (keep B k j).card = min k (B j).card := by
  have aux (i) : ((B j ∩ range i).filter fun t => before B j t < k).card = min k (before B j i) := by
    induction i with
    | zero => simp [before]
    | succ i ih =>
      rw [prev_step,range_add_one]
      by_cases h : i ∈ B j
      · rw [ite_eq_left h,inter_insert_of_mem h,filter_insert]
        split
        · rw [card_insert_of_notMem (by simp),ih]; omega
        · omega
      rw [ite_eq_right h,inter_insert_of_notMem h,ih]
  have u := aux j
  unfold before at u
  rw [inter_eq_left.mpr (M.valid j hj)] at u
  exact u

/-- A clique of size L+1 followed by vertices with at least L earlier
neighbours has edge connectivity at least L. -/
theorem dense (S : simple n B) {L : ℕ} (hn : L < n)
    (hd : ∀ i < n, min L i ≤ (B i).card) (f : ℕ → Bool) (sp : splits n f) :
    L ≤ (cross n B f).card := by
  let c := fun j => ((B j).filter fun i => f i ≠ f j).card
  rw [cross,card_sigma]
  change L ≤ ∑ j ∈ range n, c j
  let j := Nat.find sp
  obtain ⟨hj,ne⟩ := Nat.find_spec sp
  change j < n at hj
  change f j ≠ f 0 at ne
  have all : c j = (B j).card := by
    apply card_filter_eq_iff.mpr
    intro i hi
    have ij := mem_range.mp (S j hj hi)
    have eq : f i = f 0 := by
      by_contra h
      exact (Nat.find_min sp ij) ⟨by omega,h⟩
    exact fun h => ne (h.symm.trans eq)
  by_cases jl : L ≤ j
  · have e := hd j hj
    have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    omega
  have grow (t) (jt : j ≤ t) (tl : t ≤ L) : t ≤ ∑ i ∈ range (t+1), c i := by
    induction t, jt using Nat.le_induction with
    | base =>
      have e := hd j hj
      rw [sum_range_succ]; omega
    | succ t jt ih =>
      have eq : B (t+1) = range (t+1) := by
        apply eq_of_subset_of_card_le (S _ (by omega))
        rw [card_range]
        have := hd (t+1) (by omega)
        omega
      have pos : 0 < c (t+1) := by
        apply card_pos.mpr
        rw [eq]
        by_cases e : f 0 = f (t+1)
        · exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),fun h => ne (h.trans e.symm)⟩⟩
        exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩⟩
      rw [sum_range_succ]
      have := ih (by omega)
      omega
  exact (grow L (by omega) le_rfl).trans (sum_le_sum_of_subset (range_mono hn))

def extra (n k : ℕ) (B A : Rows) := (edges n A \ edges n (keep B k)).card

theorem added (M : MA n B) (k : ℕ) :
    extra n k B (keep B (k+1)) =
      ((range n).filter fun j => k < (B j).card).card := by
  have sub : edges n (keep B k) ⊆ edges n (keep B (k+1)) := by
    refine sigma_mono (fun _ h => h) ?_
    intro j i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩
  rw [extra,card_sdiff_of_subset sub,edges,edges,card_sigma,card_sigma]
  have eq : (∑ j ∈ range n, (keep B (k+1) j).card) =
      (∑ j ∈ range n, (keep B k j).card) + ((range n).filter fun j => k < (B j).card).card := by
    have t : ((range n).filter fun j => k < (B j).card).card =
        ∑ j ∈ range n, if k < (B j).card then 1 else 0 := by
      rw [← sum_filter]; simp
    rw [t,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [growth M _ (mem_range.mp hj),growth M _ (mem_range.mp hj)]
    split <;> omega
  omega

variable {a : ℕ}

private theorem inter_range (i j : ℕ) : range i ∩ range j = range (min i j) := by
  ext x
  simp

/-- Maximum required count for threshold k given capped connectivity a. -/
def cost (n k a : ℕ) := if a ≤ k then n-k-2 else n-k-1

theorem upper (M : MA n B) {l : ℕ} (mc : mincut n l B) :
    Fixes n k B (keep B (k+1)) ∧ extra n k B (keep B (k+1)) ≤ cost n k (min l (k+1)) := by
  refine ⟨sufficient M k, ?_⟩
  rw [added M]
  let more := (range n).filter fun j => k < (B j).card
  have sub : more ⊆ range n \ range (k+1) := by
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    have bound := card_le_card (M.valid j (mem_range.mp h))
    rw [card_range] at bound
    exact mem_sdiff.mpr ⟨h,fun e => by have := mem_range.mp e; omega⟩
  unfold cost
  split
  case isFalse =>
    have le := card_le_card sub
    rw [card_sdiff,inter_range,card_range,card_range] at le
    change more.card ≤ _
    omega
  by_cases hn : k+1 < n
  · have strict : more ⊂ range n \ range (k+1) := by
      refine ⟨sub,fun h => ?_⟩
      have good (i) (hi : i < n) (lo : k+1 ≤ i) : k < (B i).card :=
        (mem_filter.mp (h (mem_sdiff.mpr ⟨mem_range.mpr hi,by simp; omega⟩))).2
      have eq : B (k+1) = range (k+1) :=
        eq_of_subset_of_card_le (M.valid _ hn) (by rw [card_range]; exact good _ hn le_rfl)
      obtain ⟨f,sp,hf⟩ := mc.2
      have dm : ∀ i < n, min (k+1) i ≤ (B i).card := by
        intro i hi
        by_cases l : k+1 ≤ i
        · have := good i hi l; omega
        have m := M.best i (k+1) (by omega) hn
        rw [before,eq,inter_eq_right.mpr (range_mono (by omega)),card_range] at m
        omega
      have := dense M.valid hn dm f sp
      omega
    have lt := card_lt_card strict
    rw [card_sdiff_of_subset (range_mono hn.le),card_range,card_range] at lt
    change more.card ≤ _
    omega
  · have emp : more = ∅ := eq_empty_of_forall_notMem (fun y hy => by
      obtain ⟨a,b⟩ := mem_sdiff.mp (sub hy)
      exact b (range_mono (Nat.le_of_not_lt hn) a))
    change more.card ≤ _
    rw [emp,card_empty]; omega

/-- Clique 0,...,k, followed by independent vertices adjacent to all
clique vertices, except the final vertex, adjacent only to the first a vertices. -/
def family (n k a : ℕ) : Rows :=
  fun j => range (min j (if j+1 = n then a else k+1))

theorem family_ma (n k : ℕ) (ha : a ≤ k+1) : MA n (family n k a) := by
  refine ⟨fun j _ => range_mono (min_le_left ..),fun i j ij jn => ?_⟩
  have h := prev_le (family n k a) j i
  have l : before (family n k a) j i ≤ (family n k a j).card := card_le_card inter_subset_left
  simp only [family,card_range] at l h ⊢
  split_ifs at * <;> omega

def one (z : ℕ) : ℕ → Bool := fun i => decide (i = z)
theorem split_one (z : ℕ) (hz : z < n) (nz : 0 < z) : splits n (one z) :=
  ⟨z,hz,by simp [one,show 0 ≠ z by omega]⟩

theorem single (ha : a ≤ k+1) (h : ∀ i < n, A i ⊆ family n k a i) (jk : k < j ∨ j+1 = n) (jn : j < n) :
    (cross n A (one j)).card = (A j).card := by
  have core (i) (hi : i < n) (z) (hz : z ∈ A i) : z ≠ j := by
    have := mem_range.mp (h i hi hz : z ∈ range _)
    split_ifs at * <;> omega
  rw [cross,card_sigma,sum_eq_single_of_mem j (mem_range.mpr jn)]
  · apply card_filter_eq_iff.mpr
    intro z hz
    simp [one,core j jn z hz]
  · intro i hi ne
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro z hz
    simp [one,ne,core i (mem_range.mp hi) z hz]

theorem example_min (hn : 2 ≤ n) (ha : a ≤ k+1) (an : a < n) :
    mincut n a (family n k a) ∧ mincut n (min a k) (keep (family n k a) k) := by
  have M := family_ma n k ha
  have lb (i) : min a i ≤ (family n k a i).card := by
    simp only [family,card_range]; split <;> omega
  have ub : (family n k a (n-1)).card = a := by
    simp only [family,card_range]; split <;> omega
  have sp := split_one (n := n) (n-1) (by omega) (by omega)
  have le : ∀ i < n, keep (family n k a) k i ⊆ family n k a i := fun _ _ => filter_subset _ _
  refine ⟨⟨dense M.valid an (fun i _ => lb i), one (n-1),sp,?_⟩,
    ⟨dense (fun i hi => (le i hi).trans (M.valid i hi)) (by omega) ?_,one (n-1),sp,?_⟩⟩
  · exact (single (n := n) (A := family n k a) ha (fun _ _ _ h => h)
      (Or.inr (by omega)) (by omega)).trans ub
  · intro i hi
    rw [growth M _ hi]
    have := lb i
    omega
  · rw [single ha le (Or.inr (by omega)) (by omega),growth M _ (by omega),ub,min_comm]

theorem forced (ha : a ≤ k+1) (H : Fixes n k (family n k a) A) (i : ℕ) (hi : i < n) :
    A i = family n k a i := by
  apply eq_of_subset_of_card_le (H.upper i hi)
  have m := card_le_card (H.lower i hi)
  rw [growth (family_ma n k ha) _ hi] at m
  by_cases lo : (family n k a i).card ≤ k
  · rwa [min_eq_right lo] at m
  have ki : k < i := by simp only [family,card_range] at lo; split_ifs at lo <;> omega
  by_cases sm : (A i).card ≤ k
  · have e := H.exactCut (one i) ((single ha H.upper (Or.inl ki) hi).trans_le sm)
    have ce := congrArg Finset.card e
    rw [single ha H.upper (Or.inl ki) hi,
      single (n := n) (k := k) (A := family n k a) ha (fun _ _ _ h => h) (Or.inl ki) hi] at ce
    exact ce.ge
  simp only [family,card_range]
  split <;> omega

/-- Exact worst repair cost, classified by connectivity truncated at k+1.
The matching instance has connectivity a, even for k ≥ n or a = 0. -/
theorem sharp (hn : 2 ≤ n) (ha : a ≤ k+1) (an : a < n) :
    (∀ B l, MA n B → mincut n l B → min l (k+1) = a →
      ∃ A, Fixes n k B A ∧ extra n k B A ≤ cost n k a) ∧
    ∃ B, MA n B ∧ mincut n a B ∧ mincut n (min a k) (keep B k) ∧
      ∀ A, Fixes n k B A → extra n k B A = cost n k a := by
  refine ⟨fun B l M mc h => ⟨keep B (k+1),by rw [← h]; exact upper M mc⟩,
    family n k a,family_ma n k ha,(example_min hn ha an).1,(example_min hn ha an).2,?_⟩
  intro A H
  have same : edges n A = edges n (keep (family n k a) (k+1)) := by
    ext ⟨i,z⟩
    simp only [edges,mem_sigma,mem_range]
    by_cases hi : i < n
    · rw [forced ha H i hi,forced ha (sufficient (family_ma n k ha) k) i hi]
    simp [hi]
  unfold extra
  rw [same]
  rw [← extra, added (family_ma n k ha)]
  have eq : ((range n).filter fun i => k < (family n k a i).card) =
      range (if a ≤ k then n-1 else n) \ range (k+1) := by
    ext i
    simp only [mem_filter,mem_range,family,card_range,mem_sdiff]
    split_ifs <;> omega
  rw [eq,card_sdiff,inter_range,card_range,card_range]
  unfold cost
  split <;> omega

end AlgorithmAnalysis.Repair
