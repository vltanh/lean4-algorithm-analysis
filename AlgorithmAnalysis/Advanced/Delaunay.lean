module
public import AlgorithmAnalysis.Advanced.NutsBolts
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma

/-! Backwards analysis of incremental Delaunay construction. One slot is
an edge with both incident triangles (one at the fixed exterior). Its
conflict set is the union of their open circumdisks on the input.
The geometry interface uses a fixed enclosing triangle. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Delaunay
open Finset
variable {U S : Finset ℕ} {k i : ℕ}

structure Slots where
  all : Finset ℕ
  support : ℕ → Finset ℕ
  bad : ℕ → Finset ℕ
  small : ∀ e ∈ all, (support e).card ≤ 4

def active (A : Slots) (S : Finset ℕ) :=
  A.all.filter fun e => A.support e ⊆ S ∧ Disjoint S (A.bad e)

def born (A : Slots) (S : Finset ℕ) (i : ℕ) :=
  active A S \ active A (S.erase i)

def lost (A : Slots) (S : Finset ℕ) (i : ℕ) :=
  active A S \ active A (insert i S)

def width (A : Slots) (U : Finset ℕ) (e : ℕ) := (U ∩ A.bad e).card

def structural (A : Slots) (U : Finset ℕ) :=
  ∀ S ⊆ U, (active A S).card = 3*S.card+3

variable (A : Slots)

theorem defining (S : Finset ℕ) (i : ℕ) {e} :
    e ∈ born A S i ↔ e ∈ active A S ∧ i ∈ A.support e := by
  rw [born,mem_sdiff]
  refine and_congr_right fun a => ?_
  obtain ⟨m,d,g⟩ := mem_filter.mp a
  constructor
  · intro b
    by_contra t
    exact b (mem_filter.mpr ⟨m,fun j l => mem_erase.mpr
      ⟨fun v => t (v ▸ l),d l⟩,g.mono_left (erase_subset _ _)⟩)
  intro r w
  exact (mem_erase.mp ((mem_filter.mp w).2.1 r)).1 rfl

theorem killing {e} : e ∈ lost A S i ↔ e ∈ active A S ∧ i ∈ A.bad e := by
  rw [lost,mem_sdiff]
  refine and_congr_right fun a => ?_
  obtain ⟨m,d,g⟩ := mem_filter.mp a
  rw [active,mem_filter]
  simp [m,d.trans (subset_insert i S),disjoint_insert_left,g]

theorem creation (S : Finset ℕ) (w : ℕ → ℕ) :
    (∑ i ∈ S, ∑ e ∈ born A S i, w e) ≤ 4 * ∑ e ∈ active A S, w e := by
  calc
    _ = ∑ i ∈ S, ∑ e ∈ active A S, if i ∈ A.support e then w e else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      exact sum_congr (by ext e; rw [defining A S i,mem_filter]) (by intros; rfl)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro e m
      rw [← sum_filter,sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (card_le_card (show {i ∈ S | i ∈ A.support e} ⊆ A.support e from
        fun _ b => (mem_filter.mp b).2)).trans (A.small _ (mem_filter.mp m).1)

theorem incidence (U S : Finset ℕ) :
    (∑ i ∈ U \ S, (lost A S i).card) = ∑ e ∈ active A S, width A U e := by
  calc
    _ = ∑ i ∈ U \ S, ∑ e ∈ active A S, if i ∈ A.bad e then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      rw [sum_boole,Nat.cast_id]
      exact congrArg card (by ext e; rw [killing,mem_filter])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e m
      have d := (mem_filter.mp m).2.2
      rw [sum_boole,Nat.cast_id,width]
      apply congrArg card
      ext i
      simp only [mem_filter,mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun b => disjoint_left.mp d b h.2⟩,h.2⟩⟩

theorem adjacent (U : Finset ℕ) (k : ℕ) (W : Finset ℕ → ℕ → ℕ) :
    (∑ S ∈ U.powersetCard k, ∑ i ∈ U \ S, W S i) =
    ∑ T ∈ U.powersetCard (k+1), ∑ i ∈ T, W (T.erase i) i := by
  rw [← sum_sigma (U.powersetCard k) (fun S => U \ S) (fun p => W p.1 p.2),
    ← sum_sigma (U.powersetCard (k+1)) (fun S => S) (fun p => W (p.1.erase p.2) p.2)]
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
    (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,i⟩ h
    obtain ⟨⟨a,b⟩,c,d⟩ := (show (S⊆U ∧ S.card=k) ∧ i∈U ∧ i∉S by
      simpa only [mem_sigma,mem_powersetCard,mem_sdiff] using h)
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset c a,
      (card_insert_of_notMem d).trans (by rw [b])⟩,mem_insert_self ..⟩
  · rintro ⟨S,i⟩ h
    obtain ⟨⟨a,b⟩,c⟩ := (show (S⊆U ∧ S.card=k+1) ∧ i∈S by
      simpa only [mem_sigma,mem_powersetCard] using h)
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans a,by
      simp [card_erase_of_mem c,b]⟩,mem_sdiff.mpr ⟨a c,notMem_erase _ _⟩⟩
  · rintro ⟨S,i⟩ h
    simp [erase_insert ((mem_sdiff.mp (mem_sigma.mp h).2).2)]
  · rintro ⟨S,i⟩ h
    simp [insert_erase (show i∈S from (mem_sigma.mp h).2)]
  rintro ⟨S,i⟩ h
  simp [erase_insert ((mem_sdiff.mp (mem_sigma.mp h).2).2)]


theorem deletions (g : structural A U) (sub : S ⊆ U) (h : i∈S) :
    (lost A (S.erase i) i).card ≤ (born A S i).card := by
  rw [lost,insert_erase h,born]
  have t := g _ ((erase_subset i S).trans sub)
  have w := g S sub
  have a := card_le_card (erase_subset i S)
  have b := card_sdiff_add_card_inter (active A (S.erase i)) (active A S)
  have c := card_sdiff_add_card_inter (active A S) (active A (S.erase i))
  rw [inter_comm] at c
  omega

theorem constant_changes (g : structural A U) (sub : S ⊆ U) (p : 0 < S.card) :
    (∑ i ∈ S, (born A S i).card) ≤ 24*S.card := by
  have b := creation A S (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,g _ sub] at b
  omega

theorem location (g : structural A U) (k : ℕ) :
    (∑ S ∈ U.powersetCard k, ∑ e ∈ active A S, width A U e) ≤
      U.card.choose k * (U.card-k) * 24 := by
  simp_rw [← incidence]
  rw [adjacent U k (fun S i => (lost A S i).card),← Nat.choose_succ_right_eq]
  calc
    _ ≤ ∑ T ∈ U.powersetCard (k+1), (k+1)*24 := by
      apply sum_le_sum
      intro T h
      obtain ⟨m,v⟩ := mem_powersetCard.mp h
      apply (sum_le_sum (fun i h => deletions A g m h)).trans
      rw [mul_comm,← v]
      exact constant_changes A g m (by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,mul_assoc]

def total (U : Finset ℕ) (k : ℕ) :=
  ∑ S ∈ U.powersetCard k, ∑ i ∈ S, ∑ e ∈ born A S i, width A U e

theorem lists (g : structural A U) (k : ℕ) :
    total A U k ≤ U.card.choose k * (U.card-k) * 96 := by
  let b := location A g k
  unfold total
  refine (sum_le_sum (fun S _ => creation A S (width A U))).trans ?_
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left 4 b).trans_eq (by ring)

def average (U : Finset ℕ) (k : ℕ) : ℚ :=
  (total A U k : ℚ) / (U.card.choose k : ℚ) / k

theorem one (g : structural A U) (k : ℕ) (h : k < U.card) :
    average A U (k+1) ≤ (U.card:ℚ)*96*(1/((k:ℚ)+1)) := by
  have a : total A U (k+1) ≤ U.card*96*U.card.choose (k+1) := by
    apply (lists A g _).trans
    calc
      _ ≤ U.card.choose (k+1)*U.card*96 := by gcongr; exact Nat.sub_le _ _
      _ = _ := by ring
  have e : (0:ℚ) < U.card.choose (k+1) := by exact_mod_cast Nat.choose_pos h
  rw [average,Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (div_le_iff₀ e).mpr (by exact_mod_cast a)

/-- The initial three slots have at most n conflicts each. A reverse
pointer finds a first incident conflict, and subsequent scans can
be charged to destroyed slots, each destroyed at most once. -/
def expected (U : Finset ℕ) : ℚ :=
  3*(U.card:ℚ) + ∑ i ∈ range U.card, average A U (i+1)

theorem logarithmic (g : structural A U) :
    expected A U ≤ 3*(U.card:ℚ)+U.card*96*((Nat.log 2 U.card:ℚ)+1) := by
  have e (n : ℕ) : (∑ i ∈ range n, (1:ℚ)/(i+1)) = PivotMean.harmonic n := by
    induction n with
    | zero => simp [PivotMean.harmonic]
    | succ n ih => rw [sum_range_succ,ih,PivotMean.harmonic]
  unfold expected
  apply add_le_add le_rfl
  refine (sum_le_sum (fun i h => one A g i (mem_range.mp h))).trans ?_
  rw [← mul_sum,e]
  exact mul_le_mul_of_nonneg_left (NutsBolts.harmonic_bound _) (by positivity)


abbrev Pt := ℝ × ℝ
structure Disk where
  a : ℝ
  b : ℝ
  c : ℝ

def gap (D : Disk) (p : Pt) := p.1^2+p.2^2 + D.a*p.1 + D.b*p.2 + D.c
def blend (C D : Disk) (p : Pt) : Disk :=
  let t := gap D p / (gap D p - gap C p)
  ⟨t*C.a+(1-t)*D.a,t*C.b+(1-t)*D.b,t*C.c+(1-t)*D.c⟩

theorem combo (C D : Disk) (p z : Pt) :
    let t := gap D p / (gap D p - gap C p)
    gap (blend C D p) z = t*gap C z + (1-t)*gap D z := by
  simp only [gap,blend]
  ring

theorem fan {C D : Disk} {p : Pt} (a : gap C p < 0) (b : 0 < gap D p) :
    gap (blend C D p) p = 0 ∧
    (∀ z, gap C z = 0 → gap D z = 0 → gap (blend C D p) z = 0) ∧
    ∀ z, gap (blend C D p) z < 0 → gap C z < 0 ∨ gap D z < 0 := by
  have h : 0 < gap D p - gap C p := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [combo]
    have e := div_mul_cancel₀ (gap D p) h.ne'
    linarith
  · intro z u v
    rw [combo,u,v]
    simp
  intro z u
  by_contra! w
  rw [combo] at u
  have t := div_nonneg b.le h.le
  have q := (div_le_one h).mpr (show gap D p ≤ gap D p - gap C p by linarith)
  exact u.not_ge (add_nonneg (mul_nonneg t w.1) (mul_nonneg (sub_nonneg.mpr q) w.2))

def candidates (P : ℕ → Pt) (U : Finset ℕ) (D : Disk) :=
  U.filter fun i => gap D (P i) < 0

theorem redistribute (P : ℕ → Pt) (U : Finset ℕ) {C D : Disk} {p : Pt}
    (a : gap C p < 0) (b : 0 < gap D p) :
    let E := blend C D p
    ((candidates P U C ∪ candidates P U D).filter fun i => gap E (P i) < 0) =
      candidates P U E := by
  dsimp only
  ext i
  simp only [candidates,mem_filter,mem_union]
  exact ⟨fun h => ⟨h.1.elim And.left And.left,h.2⟩,fun h =>
    ⟨((fan a b).2.2 _ h.2).imp (And.intro h.1) (And.intro h.1),h.2⟩⟩

def scans (A : Slots) (U S : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => (∑ e ∈ lost A S i, width A U e) + scans A U (insert i S) l
def builds (A : Slots) (U S : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => (∑ e ∈ born A (insert i S) i, width A U e) + builds A U (insert i S) l

theorem amortize (U S : Finset ℕ) (l : List ℕ) (nd : l.Nodup)
    (new : ∀ i∈l, i∉S) :
    scans A U S l ≤ (∑ e ∈ active A S, width A U e) + builds A U S l := by
  induction l generalizing S with
  | nil => simp [scans]
  | cons i l ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    have b := ih (insert i S) nd (by
      intro j h
      simp only [mem_insert,not_or]
      exact ⟨fun e => n (e ▸ h),new _ (List.mem_cons_of_mem _ h)⟩)
    have sum_sdiff_inter (B C : Finset ℕ) (w : ℕ → ℕ) : (∑ e ∈ B \ C, w e) + (∑ e ∈ B ∩ C, w e) = ∑ e ∈ B, w e := by
      have q : B \ (B ∩ C) = B \ C := by ext; simp
      rw [← q]; exact sum_sdiff inter_subset_left
    have e := sum_sdiff_inter (active A S) (active A (insert i S)) (width A U)
    have d := sum_sdiff_inter (active A (insert i S)) (active A S) (width A U)
    rw [inter_comm] at d
    simp only [scans,builds,lost,born,erase_insert (new i (by simp))]
    omega

/-- At an enclosing edge use the inward affine distance L to the edge. -/
theorem boundary (C : Disk) (L : Pt → ℝ) (p : Pt) (a : gap C p < 0) (b : 0 < L p) :
    let E := fun z => gap C z - gap C p / L p * L z
    E p = 0 ∧ (∀ z, L z = 0 → E z = gap C z) ∧
      ∀ z, 0 ≤ L z → E z < 0 → gap C z < 0 := by
  dsimp only
  refine ⟨by rw [div_mul_cancel₀ _ b.ne',sub_self],fun z e => by simp [e],?_⟩
  intro z u v
  exact (sub_neg.mp v).trans_le (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg a.le b.le) u)

end AlgorithmAnalysis.Delaunay
