module
public import AlgorithmAnalysis.Profile.Prices.Minimum
public import AlgorithmAnalysis.Profile.Tests.Single

/-!
# Bounded score ranges

A test has a ceiling on the specified box. Partitioning the grid into chains
costs one probe per part. The fee at the top of the box is the smallest
ceiling for the targets in that part, including for nonseparable competitors.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {P : Type} [PartialOrder P]

theorem Line.list {A : Finset P} (a : Line A) :
    ∃ l : List P, l.Pairwise (· ≤ ·) ∧ ∀ x, x ∈ l ↔ x ∈ A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨[],by simp⟩
    obtain ⟨x,hx,m⟩ := exists_minimal ne
    obtain ⟨l,sorted,mem⟩ := ih (A.erase x) (erase_ssubset hx)
      fun _ y _ z => a _ (mem_of_mem_erase y) _ (mem_of_mem_erase z)
    refine ⟨x::l,List.pairwise_cons.mpr ⟨?_,sorted⟩,?_⟩
    · intro y hy
      have u := mem_of_mem_erase ((mem _).mp hy)
      exact (a x hx y u).elim id (m u)
    · intro y
      rw [List.mem_cons,mem,mem_erase]
      by_cases eq : y = x
      · simp [eq,hx]
      · simp [eq]

theorem Adequate.partition {U : Finset P} {k : ℕ} {F : Fin k → P → ℕ}
    (h : Adequate U F) (mono : ∀ i, Monotone (F i)) :
    ∃ C : Fin k → List P,
      (∀ i, (C i).Pairwise (· ≤ ·) ∧ ∀ x ∈ C i, x ∈ U ∧ Exposes U (F i) x) ∧
      ∀ x ∈ U, ∃! i, x ∈ C i := by
  classical
  have ex := (adequate_iff mono).mp h
  let A i := U.filter fun x => ∃ hx : x ∈ U, (ex x hx).choose = i
  have mem (i) (x) : x ∈ A i ↔ ∃ hx : x ∈ U, (ex x hx).choose = i :=
    ⟨fun p => (mem_filter.mp p).2,fun ⟨hx,e⟩ => mem_filter.mpr ⟨hx,hx,e⟩⟩
  have cert (i) (x) (hx : x ∈ A i) : x ∈ U ∧ Exposes U (F i) x := by
    obtain ⟨m,rfl⟩ := (mem i x).mp hx
    exact ⟨m,(ex x m).choose_spec⟩
  have line (i) : Line (A i) := by
    intro x hx y hy
    obtain ⟨a,b⟩ := cert i x hx
    obtain ⟨c,d⟩ := cert i y hy
    exact (le_total (F i x) (F i y)).imp (b y c) (d x a)
  choose C pair per using fun i => (line i).list
  refine ⟨C, fun i => ⟨pair i,fun x hx => cert i x ((per i x).mp hx)⟩,fun x hx => ?_⟩
  exact ⟨(ex x hx).choose,(per _ x).mpr ((mem _ _).mpr ⟨hx,rfl⟩),fun i hi => by
    obtain ⟨_,e⟩ := (mem i x).mp ((per i x).mp hi)
    exact e.symm⟩

variable {I : Type} [Fintype I] [DecidableEq I]

def Limited (b : I → ℕ) (r : ℕ) (f : (I → ℕ) → ℕ) :=
  Monotone f ∧ Diminishing f ∧ f b ≤ r

def Fits (b : I → ℕ) (r k : ℕ) :=
  ∃ C : Fin k → List (I → ℕ),
    (∀ i, (C i).Pairwise (· ≤ ·) ∧ (∀ x ∈ C i, x ≤ b) ∧ fee (rates b (C i)) b ≤ r) ∧
    ∀ x ≤ b, ∃! i, x ∈ C i

/-- A simultaneous restriction on the number of prices and on their magnitudes. -/
theorem limited_iff (b : I → ℕ) (r k : ℕ) :
    Supports (box b) (Limited b r) k ↔ Fits b r k := by
  constructor
  · rintro ⟨F,m,h⟩
    obtain ⟨C,cert,all⟩ := h.partition fun i => (m i).1
    refine ⟨C,?_,fun x hx => all x (mem_box.mpr hx)⟩
    intro i
    obtain ⟨pair,per⟩ := cert i
    have inside := fun x hx => mem_box.mp (per x hx).1
    obtain ⟨mono,dim,top⟩ := m i
    have best := fee_minimum pair inside mono dim (fun x hx => (per x hx).2) b le_rfl
    exact ⟨pair,inside,(Nat.le_add_left _ _).trans (best.trans top)⟩
  · rintro ⟨C,cert,all⟩
    let F i := fee (rates b (C i))
    refine ⟨F,fun i => ⟨fee_mono _,(rates_falling b (C i)).diminishing,(cert i).2.2⟩,
      (adequate_iff fun _ => fee_mono _).mpr ?_⟩
    intro x hx
    obtain ⟨i,hi,_⟩ := all x (mem_box.mp hx)
    exact ⟨i,rates_expose (cert i).1 (cert i).2.1 x hi⟩


theorem fee_top (b : I → ℕ) : fee (rates b [b]) b = total b := by
  apply sum_congr rfl
  intro i _
  have eq : ∀ r ∈ range (b i), rates b [b] i r = 1 := by
    intro r hr
    simp [rates,impose,mem_range.mp hr,room]
  rw [sum_congr rfl eq]
  simp

theorem top_bound {b : I → ℕ} {r k : ℕ} (h : Supports (box b) (Limited b r) k) :
    total b ≤ r := by
  obtain ⟨F,prices,e⟩ := h
  obtain ⟨i,ex⟩ := (adequate_iff (fun i => (prices i).1)).mp e b (mem_box.mpr le_rfl)
  obtain ⟨m,d,limit⟩ := prices i
  have lower := fee_minimum (l := [b]) (b := b) (by simp) (by simp) m d (by simpa using ex) b le_rfl
  rw [fee_top] at lower
  exact (Nat.le_add_left _ _).trans (lower.trans limit)

/-- With unrestricted family size, exposing the top already forces the
smallest possible ceiling. A family of single caps attains it. -/
theorem ceiling_iff (b : I → ℕ) (r : ℕ) :
    (∃ k, Supports (box b) (Limited b r) k) ↔ total b ≤ r := by
  refine ⟨fun ⟨_,h⟩ => top_bound h,?_⟩
  intro bound
  obtain ⟨F,caps,ok⟩ := (single_count b _).mpr le_rfl
  refine ⟨_,F,?_,ok⟩
  intro i
  obtain ⟨t,eq⟩ := caps i
  rw [eq]
  exact ⟨cap_mono _,cap_diminishing _,(sum_le_sum (fun j _ => min_le_right (t j) (b j))).trans bound⟩

end AlgorithmAnalysis.Profile
