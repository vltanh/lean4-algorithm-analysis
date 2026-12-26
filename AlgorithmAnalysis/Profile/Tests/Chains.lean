module
public import AlgorithmAnalysis.Profile.Basic

/-!
# Finite chain covers

A covering assigns each point a natural label below a bound. Comparable
points may share a label. The assignment outside the domain is immaterial.
The proof of Dilworth's theorem splits the domain at a large antichain and
relabels the upper chains at their points of intersection.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {P : Type} [PartialOrder P] {A D U : Finset P} {k : ℕ} {f g : P → ℕ}

def WidthLE (U : Finset P) (k : ℕ) := ∀ A ⊆ U, Thin A → A.card ≤ k

structure Chains (U : Finset P) (k : ℕ) (f : P → ℕ) : Prop where
  small : ∀ x ∈ U, f x < k
  chain : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x ≤ y ∨ y ≤ x

theorem Chains.injective (h : Chains U k f) (s : A ⊆ U) (a : Thin A) :
    Set.InjOn f ↑A := by
  intro x hx y hy e
  rcases h.chain x (s hx) y (s hy) e with xy | yx
  · exact a x hx y hy xy
  · exact (a y hy x hx yx).symm

theorem Chains.width (h : Chains U k f) : WidthLE U k := by
  intro A s a
  rw [← card_range k]
  exact card_le_card_of_injOn f (fun x hx => mem_range.mpr (h.small x (s hx)))
    (h.injective s a)

/-- A largest antichain of size equal to the label budget meets every chain. -/
theorem Chains.meets (h : Chains U k f) (s : A ⊆ U) (a : Thin A) (size : A.card = k)
    (x : P) (hx : x ∈ U) : ∃ y ∈ A, f y = f x := by
  have eq : A.image f = range k := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (h.small _ (s hz))
    · rw [card_range, card_image_of_injOn (h.injective s a), size]
  exact mem_image.mp (eq.symm ▸ mem_range.mpr (h.small x hx) : f x ∈ A.image f)

theorem WidthLE.comparable (bound : WidthLE U k) (s : A ⊆ U) (a : Thin A)
    (size : A.card = k) (x : P) (hx : x ∈ U) : ∃ y ∈ A, x ≤ y ∨ y ≤ x := by
  classical
  by_contra! none
  have fresh : x ∉ A := fun h => (none x h).1 le_rfl
  have thin : Thin (insert x A) := by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|p <;> rcases mem_insert.mp hv with rfl|q
    · rfl
    · exact ((none _ q).1 e).elim
    · exact ((none _ p).2 e).elim
    · exact a _ p _ q e
  have b := bound _ (insert_subset hx s) thin
  rw [card_insert_of_notMem fresh, size] at b
  exact Nat.not_succ_le_self _ b

/-- Split a poset into the ideal below A and the filter above A.
An upper point gets the label of its unique contact in A. -/
theorem chains_join [DecidableEq P] (a : Thin A) (size : A.card = k)
    (s : A ⊆ D) (t : A ⊆ U) (lo : ∀ x ∈ D, ∃ y ∈ A, x ≤ y)
    (hi : ∀ x ∈ U, ∃ y ∈ A, y ≤ x)
    (d : Chains D k f) (u : Chains U k g) : ∃ h, Chains (D ∪ U) k h := by
  classical
  have left (x : P) (hx : x ∈ D) : ∃ y ∈ A, f y = f x ∧ x ≤ y := by
    obtain ⟨y,hy,e⟩ := d.meets s a size x hx
    refine ⟨y,hy,e,?_⟩
    rcases d.chain _ hx _ (s hy) e.symm with b|b
    · exact b
    obtain ⟨z,hz,xz⟩ := lo x hx
    exact xz.trans_eq (a _ hy _ hz (b.trans xz)).symm
  have right (x : P) (hx : x ∈ U) : ∃ y ∈ A, g y = g x ∧ y ≤ x := by
    obtain ⟨y,hy,e⟩ := u.meets t a size x hx
    refine ⟨y,hy,e,?_⟩
    rcases u.chain _ (t hy) _ hx e with b|b
    · exact b
    obtain ⟨z,hz,zx⟩ := hi x hx
    exact (a _ hz _ hy (zx.trans b)).symm.trans_le zx
  have tag (x : P) (hx : x ∈ D ∪ U) : ∃ y ∈ A,
      (x ∈ D ∧ f y = f x ∧ x ≤ y) ∨ (x ∈ U ∧ g y = g x ∧ y ≤ x) := by
    rcases mem_union.mp hx with p|q
    · obtain ⟨y,hy,k⟩ := left _ p
      exact ⟨y,hy,.inl ⟨p,k⟩⟩
    obtain ⟨y,hy,k⟩ := right _ q
    exact ⟨y,hy,.inr ⟨q,k⟩⟩
  let pivot (x : P) := if hx : x ∈ D ∪ U then (tag x hx).choose else x
  have spec (x : P) (hx : x ∈ D ∪ U) : pivot x ∈ A ∧
      ((x ∈ D ∧ f (pivot x) = f x ∧ x ≤ pivot x) ∨
        (x ∈ U ∧ g (pivot x) = g x ∧ pivot x ≤ x)) := by
    simpa only [pivot, dite_eq_left hx] using (tag x hx).choose_spec
  refine ⟨fun x => f (pivot x), fun x h => d.small _ (s (spec x h).1), ?_⟩
  intro x hx y hy e
  have eq := d.injective s a (spec x hx).1 (spec y hy).1 e
  rcases (spec x hx).2 with ⟨p,b,i⟩|⟨p,b,i⟩ <;>
    rcases (spec y hy).2 with ⟨q,c,j⟩|⟨q,c,j⟩
  · exact d.chain x p y q (b.symm.trans ((congrArg f eq).trans c))
  · exact .inl ((i.trans_eq eq).trans j)
  · exact .inr ((j.trans_eq eq.symm).trans i)
  · exact u.chain x p y q (b.symm.trans ((congrArg g eq).trans c))

/-- Dilworth's theorem in the form used to construct scalar observations.
The empty domain permits a budget of zero. -/
theorem chain_cover_iff (U : Finset P) (k : ℕ) : (∃ f, Chains U k f) ↔ WidthLE U k := by
  classical
  refine ⟨fun ⟨_,h⟩ => h.width, ?_⟩
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    intro h
    by_cases ne : U.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨x,hx,minimal⟩ := exists_minimal ne
    obtain ⟨y,hy,maximal⟩ := exists_maximal (s := U.filter (x ≤ ·))
      ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
    obtain ⟨yU,xy⟩ := mem_filter.mp hy
    have pos : 1 ≤ k := by
      simpa using h {x} (singleton_subset_iff.mpr hx) (by simp [Thin])
    let R := (U.erase x).erase y
    have sub : R ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
    by_cases smaller : WidthLE R (k-1)
    · obtain ⟨f,F⟩ := ih R ((ssubset_iff_of_subset sub).mpr ⟨y,yU,notMem_erase _ _⟩)
        _ smaller
      let label (v : P) := if v ∈ R then f v else k-1
      have edge (v) (vU : v ∈ U) (vR : v ∉ R) : v = x ∨ v = y := by
        by_contra! n
        exact vR (mem_erase.mpr ⟨n.2,mem_erase.mpr ⟨n.1,vU⟩⟩)
      refine ⟨label, ?_, ?_⟩
      · intro v _
        unfold label
        split
        next hv => exact (F.small v hv).trans_le (Nat.sub_le _ _)
        next => omega
      · intro v hv w hw eq
        by_cases vr : v ∈ R <;> by_cases wr : w ∈ R <;> simp [label,vr,wr] at eq
        · exact F.chain _ vr _ wr eq
        · exact ((F.small _ vr).ne eq).elim
        · exact ((F.small _ wr).ne eq.symm).elim
        · rcases edge v hv vr with rfl|rfl <;> rcases edge w hw wr with rfl|rfl <;> first | exact Or.inl le_rfl | exact Or.inl xy | exact Or.inr xy
    unfold WidthLE at smaller
    push Not at smaller
    obtain ⟨A,s,a,lt⟩ := smaller
    have au := s.trans sub
    have size : A.card = k := by have := h _ au a; omega
    let D := U.filter fun v => ∃ z ∈ A, v ≤ z
    let T := U.filter fun v => ∃ z ∈ A, z ≤ v
    have d : D ⊆ U := filter_subset _ _
    have t : T ⊆ U := filter_subset _ _
    have yd : y ∉ D := by
      intro e
      obtain ⟨z,hz,yz⟩ := (mem_filter.mp e).2
      have eq := le_antisymm (maximal (mem_filter.mpr ⟨au hz,xy.trans yz⟩) yz) yz
      exact (mem_erase.mp (s hz)).1 eq
    have xt : x ∉ T := by
      intro e
      obtain ⟨z,hz,zx⟩ := (mem_filter.mp e).2
      exact (mem_erase.mp (mem_erase.mp (s hz)).2).1
        (le_antisymm zx (minimal (au hz) zx))
    have union : D ∪ T = U := by
      apply Subset.antisymm (union_subset d t)
      intro v hv
      obtain ⟨z,hz,vz|zv⟩ := h.comparable au a size v hv
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,z,hz,vz⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,z,hz,zv⟩)
    obtain ⟨f,F⟩ := ih D ((ssubset_iff_of_subset d).mpr ⟨y,yU,yd⟩) k
      (fun Z r => h Z (r.trans d))
    obtain ⟨g,G⟩ := ih T ((ssubset_iff_of_subset t).mpr ⟨x,hx,xt⟩) k
      (fun Z r => h Z (r.trans t))
    rw [← union]
    exact chains_join a size
      (fun i e => mem_filter.mpr ⟨au e,i,e,le_rfl⟩)
      (fun i e => mem_filter.mpr ⟨au e,i,e,le_rfl⟩)
      (fun _ e => (mem_filter.mp e).2) (fun _ e => (mem_filter.mp e).2) F G

end AlgorithmAnalysis.Profile
