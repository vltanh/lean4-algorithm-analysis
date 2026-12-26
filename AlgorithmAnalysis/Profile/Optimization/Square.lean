module
public import AlgorithmAnalysis.Profile.Prices.Range

/-!
# Price ceilings on a square grid

A family of incompatible targets gives a lower bound on the test count.
Explicit chains give the upper bounds. On the square with coordinates
in {0,1,2}, minimizing the price ceiling at the width budget requires
a partition into chains that are not all symmetric.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {b : I → ℕ} {r k : ℕ}

/-- Distinct members of D cannot share a test. Incomparable points are
already incompatible. For a comparable pair the minimum fee exceeds r. -/
theorem obstruction {D : Finset (I → ℕ)} (inside : D ⊆ box b)
    (apart : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → x ≠ y → r < fee (rates b [x, y]) b)
    (h : Supports (box b) (Limited b r) k) : D.card ≤ k := by
  classical
  obtain ⟨F, limited, complete⟩ := h
  have expose := (adequate_iff fun i => (limited i).1).mp complete
  let tag (x : ↥D) := (expose x.val (inside x.property)).choose
  have selected (x : ↥D) : Exposes (box b) (F (tag x)) x.val :=
    (expose x.val (inside x.property)).choose_spec
  have unique (i : Fin k) (x y : ↥D)
      (a : Exposes (box b) (F i) x.val) (c : Exposes (box b) (F i) y.val)
      (le : F i x.val ≤ F i y.val) : x = y := by
    have xy := a _ (inside y.property) le
    have xb := mem_box.mp (inside x.property)
    have yb := mem_box.mp (inside y.property)
    obtain ⟨mono, dim, top⟩ := limited i
    have lower := fee_minimum (l := [x.val, y.val]) (b := b) (by simp [xy])
      (by simp [xb, yb]) mono dim (by simp [a, c]) b le_rfl
    apply Subtype.ext
    by_contra ne
    have gap := apart _ x.property _ y.property xy ne
    omega
  have inj : Function.Injective tag := by
    intro x y eq
    have ex := selected x
    rw [eq] at ex
    rcases le_total (F (tag y) x.val) (F (tag y) y.val) with le | le
    · exact unique _ x y ex (selected y) le
    exact (unique _ y x (selected y) ex le).symm
  simpa using Fintype.card_le_of_injective tag inj

/-- A list of affordable chains that covers the box certifies feasibility.
Unused test slots can be filled with zero prices. -/
theorem supports_of_lists {C : List (List (I → ℕ))} {s : ℕ}
    (cert : ∀ l ∈ C, l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, x ≤ b) ∧ fee (rates b l) b ≤ s)
    (cover : ∀ x ∈ box b, ∃ l ∈ C, x ∈ l)
    (budget : s ≤ r) (size : C.length ≤ k) :
    Supports (box b) (Limited b r) k := by
  let part (i : Fin k) : List (I → ℕ) := if h : i.val < C.length then C[i.val] else []
  have ok (i : Fin k) :
      (part i).Pairwise (· ≤ ·) ∧ (∀ x ∈ part i, x ≤ b) ∧ fee (rates b (part i)) b ≤ s := by
    unfold part
    split
    next h => exact cert _ (List.getElem_mem h)
    next => simp [rates, fee]
  let F (i : Fin k) := fee (rates b (part i))
  refine ⟨F, fun i => ⟨fee_mono _, (rates_falling _ _).diminishing,
      (ok i).2.2.trans budget⟩, (adequate_iff fun _ => fee_mono _).mpr ?_⟩
  intro x hx
  obtain ⟨l, mem, inPart⟩ := cover _ hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
  let i : Fin k := ⟨j, hj.trans_le size⟩
  have id : part i = C[j] := dite_eq_left hj
  exact ⟨i, rates_expose (ok i).1 (ok i).2.1 _ (id.symm ▸ inPart)⟩

namespace Square

abbrev Point := Fin 2 → ℕ

def grid : Fin 2 → ℕ := fun _ => 2

def pt (x y : ℕ) : Point := fun i => if i = 0 then x else y

def blocked4 : Finset Point := {pt 2 0, pt 0 2, pt 1 2, pt 2 1, pt 2 2}
def blocked5 : Finset Point := {pt 2 0, pt 1 1, pt 0 2, pt 2 2}

def chains4 : List (List Point) :=
  [[pt 0 0, pt 1 0, pt 2 0], [pt 0 1, pt 0 2], [pt 1 1, pt 1 2], [pt 2 1], [pt 2 2]]

def chains5 : List (List Point) :=
  [[pt 0 0, pt 1 0, pt 2 0, pt 2 1], [pt 0 1, pt 0 2, pt 1 2], [pt 1 1], [pt 2 2]]

def chains6 : List (List Point) :=
  [[pt 0 0, pt 1 0, pt 2 0, pt 2 1], [pt 0 1, pt 0 2, pt 1 2], [pt 1 1, pt 2 2]]

theorem lower4 (h : Supports (box grid) (Limited grid 4) k) : 5 ≤ k := by
  rw [← show blocked4.card = 5 by decide]
  exact obstruction (D := blocked4) (by decide) (by decide) h

theorem lower5 (h : Supports (box grid) (Limited grid 5) k) : 4 ≤ k := by
  rw [← show blocked5.card = 4 by decide]
  exact obstruction (D := blocked5) (by decide) (by decide) h

/-- The rank of the top bounds every feasible ceiling. At the smallest
ceilings the incompatible sets improve the middle-rank lower bound. -/
theorem frontier (r k : ℕ) :
    Supports (box grid) (Limited grid r) k ↔
      (4 ≤ r ∧ 5 ≤ k) ∨ (5 ≤ r ∧ 4 ≤ k) ∨ (6 ≤ r ∧ 3 ≤ k) := by
  constructor
  · intro h
    have cap : 4 ≤ r := (show total grid = 4 by decide) ▸ top_bound h
    by_cases a : r = 4
    · subst r; exact .inl ⟨le_rfl, lower4 h⟩
    by_cases c : r = 5
    · subst r; exact .inr (.inl ⟨le_rfl, lower5 h⟩)
    obtain ⟨F, limited, complete⟩ := h
    have width := (box_width grid k).mp (complete.width fun i => (limited i).1)
    rw [show (middle grid).card = 3 by decide] at width
    exact .inr (.inr ⟨by omega, width⟩)
  rintro (⟨hr, hk⟩ | ⟨hr, hk⟩ | ⟨hr, hk⟩)
  · exact supports_of_lists (C := chains4) (s := 4) (by decide) (by decide) hr hk
  · exact supports_of_lists (C := chains5) (s := 5) (by decide) (by decide) hr hk
  · exact supports_of_lists (C := chains6) (s := 6) (by decide) (by decide) hr hk

/-- The origin's symmetric chain contains a point in every rank.
The targets at ranks one, two and four already force a span of eight. -/
theorem symmetric_lower {key : Point → List ℕ} {low : Point → ℕ}
    (H : Symmetric grid key low) {f : Point → ℕ}
    (m : Monotone f) (d : Diminishing f)
    (expose : ∀ x ≤ grid, key x = key 0 → Exposes (box grid) f x) :
    f 0 + 8 ≤ f grid := by
  have zero : (0 : Point) ≤ grid := fun _ => Nat.zero_le _
  have start : low 0 = 0 := by simpa [total] using (H.valid 0 zero).1
  have top : total grid = 4 := by decide
  have atRank (i : ℕ) (hi : i ≤ 4) :=
    H.full 0 zero i (by omega) (by omega)
  obtain ⟨x, hx, kx, rx⟩ := atRank 1 (by decide)
  obtain ⟨y, hy, ky, ry⟩ := atRank 2 (by decide)
  obtain ⟨z, hz, kz, rz⟩ := atRank 4 le_rfl
  have last : z = grid := eq_of_total_eq hz (rz.trans top.symm)
  subst z
  have xy : x ≤ y := by
    rcases H.chain x hx y hy (kx.trans ky.symm) with le | le
    · exact le
    have := total_mono le
    omega
  have triples : ∀ a ∈ box grid, ∀ c ∈ box grid, total a = 1 → total c = 2 → a ≤ c →
      8 ≤ fee (rates grid [a, c, grid]) grid := by decide
  have cost := triples x (mem_box.mpr hx) y (mem_box.mpr hy) rx ry xy
  have all : ∀ u ∈ [x, y, grid], Exposes (box grid) f u := by
    simp [expose x hx kx, expose y hy ky, expose grid le_rfl kz]
  exact (Nat.add_le_add_left cost _).trans
    (fee_minimum (by simp [xy, hx, hy]) (by simp [hx, hy]) m d all grid le_rfl)

theorem origin_schedule :
    schedule grid [0, 1] (pt 2 0) = [pt 0 0, pt 1 0, pt 2 0, pt 2 1, pt 2 2] ∧
    probe grid [0, 1] (pt 2 0) grid = 8 := by decide

/-- Even allowing the choice of symmetric decomposition and arbitrary
monotone diminishing prices, pricing each entire chain requires a ceiling
of eight. The schedule in coordinate order attains that ceiling. -/
theorem symmetric_frontier (r : ℕ) :
    (∃ key low, Symmetric grid key low ∧
      ∀ y ∈ middle grid, ∃ f, Limited grid r f ∧
        ∀ x ≤ grid, key x = key y → Exposes (box grid) f x) ↔ 8 ≤ r := by
  constructor
  · rintro ⟨key, low, H, prices⟩
    obtain ⟨y, ⟨hy, ky⟩, _⟩ := H.meets_middle (x := 0) (fun _ => Nat.zero_le _)
    obtain ⟨f, ⟨mono, dim, cap⟩, ex⟩ := prices y hy
    have need := symmetric_lower H mono dim (fun _ hx eq => ex _ hx (eq.trans ky.symm))
    omega
  intro budget
  have cover : ∀ i, grid i ≠ 0 → i ∈ [0, 1] := by decide
  have bounded : ∀ y ∈ middle grid, probe grid [0, 1] y grid ≤ 8 := by decide
  refine ⟨_, _, chainCode_spec [0, 1] cover, ?_⟩
  intro y hy
  have fit := mem_box.mp (mem_filter.mp hy).1
  obtain ⟨mono, dim, sound⟩ := probe_spec [0, 1] cover fit
  refine ⟨_, ⟨mono, dim, (bounded _ hy).trans budget⟩, ?_⟩
  intro x hx eq z _ compare
  exact sound _ (((schedule_spec [0, 1] cover fit).2 x).mpr ⟨hx, eq⟩) z compare

end Square
end AlgorithmAnalysis.Profile
