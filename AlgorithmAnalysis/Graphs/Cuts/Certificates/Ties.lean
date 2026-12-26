module
public import AlgorithmAnalysis.Graphs.Cuts.Certificates.Repair

/-!
# Prefix cuts under arbitrary maximum-adjacency tie breaking

The sets are expressed in the chosen scan order. A clique is joined to
every member of an independent set. One extra vertex sees a prescribed
proper subset of the clique.
-/

@[expose] public section
namespace AlgorithmAnalysis.Repair.Split
open Finset

structure Shape (n s r k : ℕ) where
  core : Finset ℕ
  outer : Finset ℕ
  pin : ℕ
  near : Finset ℕ
  size : core.card = s
  count : outer.card = r
  degree : near.card = k
  small : near ⊆ core
  sides : Disjoint core outer
  outside : pin ∉ core ∪ outer
  all : insert pin (core ∪ outer) = range n
  pos : 1 ≤ k
  gap : k + 2 ≤ s
  many : 2 ≤ r

variable {n s r k : ℕ} (g : Shape n s r k)

def adjacent (i j : ℕ) :=
  (i ∈ g.core ∧ j ∈ g.core) ∨ (i ∈ g.core ∧ j ∈ g.outer) ∨
  (i ∈ g.outer ∧ j ∈ g.core) ∨ (i = g.pin ∧ j ∈ g.near) ∨
  (j = g.pin ∧ i ∈ g.near)

instance (i j : ℕ) : Decidable (adjacent g i j) := by unfold adjacent; infer_instance

def rows : Rows := fun j => (range j).filter fun i => adjacent g i j

def Isolates (f : ℕ → Bool) :=
  ∀ i < n, f i = f g.pin ↔ i = g.pin

def exposed : Finset ℕ := g.outer.filter fun j => ∀ i ∈ g.core, i < j

private theorem domain {i : ℕ} : i < n ↔ i = g.pin ∨ i ∈ g.core ∨ i ∈ g.outer := by
  rw [← mem_range, ← g.all, mem_insert, mem_union]

private theorem core_nonempty : g.core.Nonempty :=
  card_pos.mp (by rw [g.size]; have := g.gap; omega)

private theorem outer_nonempty : g.outer.Nonempty :=
  card_pos.mp (by rw [g.count]; have := g.many; omega)

private theorem pin_lt : g.pin < n := (domain g).mpr (.inl rfl)
private theorem core_lt {i : ℕ} (h : i ∈ g.core) : i < n :=
  (domain g).mpr (.inr (.inl h))
private theorem outer_lt {i : ℕ} (h : i ∈ g.outer) : i < n :=
  (domain g).mpr (.inr (.inr h))

private theorem not_pin {i : ℕ} (h : i ∈ g.core ∨ i ∈ g.outer) : i ≠ g.pin := by
  rintro rfl
  exact g.outside (mem_union.mpr h)

private theorem adjacent_symm {i j : ℕ} : adjacent g i j ↔ adjacent g j i := by
  unfold adjacent
  tauto

private theorem adjacent_pin (i : ℕ) : adjacent g g.pin i ↔ i ∈ g.near := by
  have a : g.pin ∉ g.core := fun h => not_pin g (.inl h) rfl
  have b : g.pin ∉ g.outer := fun h => not_pin g (.inr h) rfl
  have c : g.pin ∉ g.near := fun h => a (g.small h)
  simp [adjacent,a,b,c]

private theorem adjacent_outer {z : ℕ} (hz : z ∈ g.outer) (i : ℕ) :
    adjacent g z i ↔ i ∈ g.core := by
  have a := disjoint_right.mp g.sides hz
  have b : z ∉ g.near := fun h => a (g.small h)
  simp [adjacent,hz,a,b,not_pin g (.inr hz)]

private def pair (u v : ℕ) : Edge := ⟨max u v,min u v⟩

private theorem pair_eq {u v a b : ℕ} (h : pair u v = pair a b) :
    u = a ∧ v = b ∨ u = b ∧ v = a := by
  have top : max u v = max a b := congrArg Sigma.fst h
  have bot : min u v = min a b := congrArg (fun e : Edge => e.2) h
  omega

private theorem pair_mem {u v : ℕ} {f : ℕ → Bool} (hu : u < n) (hv : v < n)
    (e : adjacent g u v) (diff : f u ≠ f v) : pair u v ∈ cross n (rows g) f := by
  have ne : u ≠ v := fun eq => diff (congrArg f eq)
  rcases lt_or_gt_of_ne ne with lt | lt
  · simp [pair,max_eq_right lt.le,min_eq_left lt.le,cross,rows,hv,lt,e,diff]
  · simp [pair,max_eq_left lt.le,min_eq_right lt.le,cross,rows,hu,lt,
      (adjacent_symm g).mp e,Ne.symm diff]

theorem isolated_size {f : ℕ → Bool} (iso : Isolates g f) :
    (cross n (rows g) f).card = k := by
  have eq : cross n (rows g) f = g.near.image (pair g.pin) := by
    apply Subset.antisymm
    · rintro ⟨v,u⟩ h
      simp only [cross,rows,mem_sigma,mem_filter,mem_range] at h
      obtain ⟨hv,⟨lt,e⟩,diff⟩ := h
      have hu := lt.trans hv
      by_cases a : u = g.pin
      · subst u
        exact mem_image.mpr ⟨v,(adjacent_pin g _).mp e,by
          simp [pair,max_eq_right lt.le,min_eq_left lt.le]⟩
      have b : v = g.pin := by
        by_contra ne
        exact diff ((Bool.eq_not_of_ne (mt (iso u hu).mp a)).trans
          (Bool.eq_not_of_ne (mt (iso v hv).mp ne)).symm)
      subst v
      exact mem_image.mpr ⟨u,(adjacent_pin g _).mp ((adjacent_symm g).mp e),by
        simp [pair,max_eq_left lt.le,min_eq_right lt.le]⟩
    · intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have lt := core_lt g (g.small hi)
      exact pair_mem g (pin_lt g) lt ((adjacent_pin g _).mpr hi)
        (Ne.symm (mt (iso i lt).mp (not_pin g (.inl (g.small hi)))))
  rw [eq,card_image_of_injective _ (show Function.Injective (pair g.pin) from
    fun _ _ h => by have := pair_eq h; omega),g.degree]

private theorem differing {f : ℕ → Bool} (h : splits n f) (non : ¬ Isolates g f) :
    ∃ a ∈ g.core, ∃ x ∈ g.outer, f a ≠ f x := by
  by_contra! mono
  obtain ⟨a,ha⟩ := core_nonempty g
  obtain ⟨x,hx⟩ := outer_nonempty g
  have same (i : ℕ) (hi : i < n) (ne : i ≠ g.pin) : f i = f x := by
    rcases ((domain g).mp hi).resolve_left ne with core|outer
    · exact mono i core x hx
    exact (mono a ha i outer).symm.trans (mono a ha x hx)
  have diff : f g.pin ≠ f x := by
    intro eq
    have all (i : ℕ) (hi : i < n) : f i = f x := by
      by_cases e : i = g.pin
      · exact (congrArg f e).trans eq
      exact same i hi e
    obtain ⟨i,hi,ne⟩ := h
    exact ne ((all i hi).trans (all 0 (by omega)).symm)
  exact non fun i hi => ⟨fun e => by
      by_contra ne
      exact diff (e.symm.trans (same i hi ne)),congrArg f⟩

/-- Any split other than the pin cut crosses at least one edge per core vertex. -/
theorem second_cut {f : ℕ → Bool} (h : splits n f) (non : ¬ Isolates g f) :
    s ≤ (cross n (rows g) f).card := by
  obtain ⟨a,ha,x,hx,diff⟩ := differing g h non
  let mate (y : ℕ) := if f y = f x then a else x
  refine g.size.ge.trans ?_
  apply card_le_card_of_injOn (fun y => pair y (mate y))
  · intro y hy
    change y ∈ g.core at hy
    change pair y (mate y) ∈ cross n (rows g) f
    by_cases eq : f y = f x
    · rw [show mate y = a by simp [mate,eq]]
      exact pair_mem g (core_lt g hy) (core_lt g ha) (.inl ⟨hy,ha⟩)
        (by rw [eq]; exact Ne.symm diff)
    · rw [show mate y = x by simp [mate,eq]]
      exact pair_mem g (core_lt g hy) (outer_lt g hx) (.inr (.inl ⟨hy,hx⟩)) eq
  · intro y hy z hz eq
    rcases pair_eq eq with e|⟨e₁,e₂⟩
    · exact e.1
    have only (v) (hv : mate v ∈ g.core) : mate v = a := by
      by_cases t : f v = f x
      · simp [mate,t]
      exact (disjoint_right.mp g.sides hx (by simpa [mate,t] using hv)).elim
    exact e₁.trans ((only z (e₁ ▸ hy)).trans ((only y (e₂.symm ▸ hz)).symm.trans e₂))

theorem unique_min (f : ℕ → Bool) (h : splits n f) :
    (cross n (rows g) f).card ≤ k ↔ Isolates g f := by
  refine ⟨fun small => ?_, fun iso => (isolated_size g iso).le⟩
  by_contra non
  have := (second_cut g h non).trans small
  have := g.gap
  omega

private theorem split_at {u v : ℕ} (hu : u < n) (hv : v < n) (ne : v ≠ u) :
    splits n (one u) := by
  by_cases pos : 0 < u
  · exact split_one _ hu pos
  have e : u = 0 := by omega
  exact ⟨v,hv,by simp [one,ne,← e]⟩

theorem original : mincut n k (rows g) := by
  obtain ⟨a,ha⟩ := core_nonempty g
  refine ⟨fun f h => ?_,one g.pin,split_at (pin_lt g) (core_lt g ha)
    (not_pin g (.inl ha)),isolated_size g (by intro i hi; simp [one])⟩
  by_cases iso : Isolates g f
  · exact (isolated_size g iso).ge
  exact (Nat.le_of_add_right_le g.gap).trans (second_cut g h iso)

private theorem outer_row {z : ℕ} (hz : z ∈ g.outer) : rows g z = g.core ∩ range z := by
  ext i
  simp only [rows,mem_filter,mem_inter,adjacent_symm g (i := i) (j := z),
    adjacent_outer g hz,and_comm]

/-- As soon as a full outer vertex has been selected, any unscanned
core vertex beats every remaining full outer vertex. -/
theorem ordered (ma : MA n (rows g)) {a b : ℕ} (ha : a ∈ g.outer)
    (hb : b ∈ g.outer) (lt : a < b) : b ∈ exposed g := by
  refine mem_filter.mpr ⟨hb,?_⟩
  intro c hc
  by_contra h
  have ne : b ≠ c := fun e => disjoint_right.mp g.sides hb (e.symm ▸ hc)
  have best := ma.best b c (by omega) (core_lt g hc)
  have sub : rows g b ⊆ rows g c ∩ range b := by
    rw [outer_row g hb]
    intro i hi
    obtain ⟨inK,inB⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨range_mono (by omega) inB,.inl ⟨inK,hc⟩⟩,inB⟩
  have more : rows g b ⊂ rows g c ∩ range b := by
    apply (ssubset_iff_of_subset sub).mpr
    refine ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,mem_range.mpr lt⟩,?_⟩
    · exact (adjacent_outer g ha c).mpr hc
    · rw [outer_row g hb]
      exact fun mem => disjoint_right.mp g.sides ha (mem_inter.mp mem).1
  exact (card_lt_card more).not_ge best

theorem scarce (ma : MA n (rows g)) : r-1 ≤ (exposed g).card := by
  have few : (g.outer \ exposed g).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,earlyA⟩ := mem_sdiff.mp ha
    obtain ⟨hb,earlyB⟩ := mem_sdiff.mp hb
    rcases lt_trichotomy a b with lt|eq|lt
    · exact (earlyB (ordered g ma ha hb lt)).elim
    · exact eq
    · exact (earlyA (ordered g ma hb ha lt)).elim
  rw [card_sdiff_of_subset (show exposed g ⊆ g.outer from filter_subset _ _),g.count] at few
  omega

private theorem whole {z : ℕ} (hz : z ∈ exposed g) : rows g z = g.core := by
  obtain ⟨out,beyond⟩ := mem_filter.mp hz
  rw [outer_row g out]
  exact inter_eq_left.mpr (fun i hi => mem_range.mpr (beyond i hi))

theorem incident {z : ℕ} (hz : z ∈ exposed g) {A : Rows}
    (sub : ∀ j < n, A j ⊆ rows g j) : (cross n A (one z)).card = (A z).card := by
  obtain ⟨out,beyond⟩ := mem_filter.mp hz
  have zn := outer_lt g out
  have earlier (j) (hj : j < n) (i) (hi : i ∈ A j) : i ≠ z := by
    rintro rfl
    obtain ⟨lt,e⟩ := mem_filter.mp (sub _ hj hi)
    exact (mem_range.mp lt).not_ge (beyond j ((adjacent_outer g out _).mp e)).le
  rw [cross,card_sigma,sum_eq_single_of_mem z (mem_range.mpr zn)]
  · apply card_filter_eq_iff.mpr
    intro i hi
    simp [one,earlier z zn i hi]
  · intro j hj ne
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro i hi
    simp [one,ne,earlier j (mem_range.mp hj) i hi]

theorem singleton (ma : MA n (rows g)) (z : ℕ) (hz : z ∈ exposed g) :
    splits n (one z) ∧
    (cross n (keep (rows g) k) (one z)).card = k ∧
    (cross n (rows g) (one z)).card = s := by
  obtain ⟨out,beyond⟩ := mem_filter.mp hz
  obtain ⟨i,hi⟩ := core_nonempty g
  have zn := outer_lt g out
  refine ⟨split_one _ zn (Nat.zero_lt_of_lt (beyond i hi)),?_,?_⟩
  · rw [incident g hz (A := keep (rows g) k) (fun _ _ => filter_subset _ _),
      growth ma _ zn,whole g hz,g.size]
    exact min_eq_left (Nat.le_of_add_right_le g.gap)
  · rw [incident g hz (fun _ _ => Subset.rfl),whole g hz,g.size]

theorem prefix_min (ma : MA n (rows g)) : mincut n k (keep (rows g) k) := by
  have height := scarce g ma
  have many := g.many
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (exposed g).card by omega)
  obtain ⟨sp,size,_⟩ := singleton g ma z hz
  refine ⟨?_,one z,sp,size⟩
  intro f split
  by_contra! small
  have exact := sufficient ma (k-1)
  have pos := g.pos
  rw [show k-1+1 = k by omega] at exact
  have eq := exact.exactCut f (by omega)
  rw [eq] at small
  exact small.not_ge ((original g).1 f split)

/-- Each exposed vertex needs a new edge in its own row. -/
theorem forced_exposed (ma : MA n (rows g)) (A : Rows) (h : Fixes n k (rows g) A) :
    (exposed g).card ≤ (edges n A \ edges n (keep (rows g) k)).card := by
  let D := edges n A \ edges n (keep (rows g) k)
  have sub : exposed g ⊆ D.image Sigma.fst := by
    intro z hz
    have zn := outer_lt g (mem_filter.mp hz).1
    have less : (keep (rows g) k z).card < (A z).card := by
      rw [growth ma _ zn,whole g hz,g.size,min_eq_left (Nat.le_of_add_right_le g.gap)]
      by_contra! small
      have eq := h.exactCut (one z) ((incident g hz h.upper).trans_le small)
      have sizes := congrArg Finset.card eq
      rw [incident g hz h.upper,(singleton g ma z hz).2.2] at sizes
      have := g.gap
      omega
    obtain ⟨i,hi,ne⟩ := exists_mem_notMem_of_card_lt_card less
    exact mem_image.mpr ⟨⟨z,i⟩,mem_sdiff.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr zn,hi⟩,
      fun e => ne (mem_sigma.mp e).2⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem forced (ma : MA n (rows g)) (A : Rows) (h : Fixes n k (rows g) A) :
    r-1 ≤ (edges n A \ edges n (keep (rows g) k)).card := by
  exact (scarce g ma).trans (forced_exposed g ma A h)

/-- Scanning the clique first leaves all the full outer vertices exposed. -/
theorem all_exposed (k s r : ℕ) (pos : 1 ≤ k) (gap : k+2 ≤ s) (many : 2 ≤ r) :
    ∃ g : Shape (s+r+1) s r k, MA (s+r+1) (rows g) ∧ (exposed g).card = r := by
  let g : Shape (s+r+1) s r k :=
    { core := range s
      outer := range (s+r) \ range s
      pin := s+r
      near := range k
      size := card_range _
      count := by rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range]; omega
      degree := card_range _
      small := range_mono (by omega)
      sides := disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h)
      outside := by simp
      all := by ext i; simp; omega
      pos, gap, many }
  have eq (j) (hj : j < s+r+1) : rows g j = family (s+r+1) (s-1) k j := by
    ext i
    simp only [rows,g,adjacent,mem_filter,mem_range,mem_sdiff,family]
    split <;> omega
  have ma := family_ma (s+r+1) (s-1) (a := k) (by omega)
  refine ⟨g,⟨fun _ _ => filter_subset _ _,?_⟩,?_⟩
  · intro i j ij hj
    rw [before,eq j hj,eq i (ij.trans hj)]
    exact ma.best i j ij hj
  · have all : exposed g = g.outer := by
      apply Subset.antisymm (filter_subset _ _)
      intro i hi
      refine mem_filter.mpr ⟨hi,fun j hj => ?_⟩
      simp only [g,mem_sdiff,mem_range] at hi hj
      omega
    rw [all,g.count]

theorem exists_shape (k s r : ℕ) (pos : 1 ≤ k) (gap : k+2 ≤ s) (many : 2 ≤ r) :
    ∃ g : Shape (s+r+1) s r k, MA (s+r+1) (rows g) := by
  obtain ⟨g,ma,_⟩ := all_exposed k s r pos gap many
  exact ⟨g,ma⟩

/-- Beginning with a full outer vertex attains the lower bound on the
number of full outer vertices scanned after the clique. -/
theorem scarce_sharp (k s r : ℕ) (pos : 1 ≤ k) (gap : k+2 ≤ s) (many : 2 ≤ r) :
    ∃ g : Shape (s+r+1) s r k, MA (s+r+1) (rows g) ∧ (exposed g).card = r-1 := by
  let g : Shape (s+r+1) s r k :=
    { core := (range (s+1)).erase 0
      outer := insert 0 (range (s+r) \ range (s+1))
      pin := s+r
      near := (range (k+1)).erase 0
      size := by rw [card_erase_of_mem (by simp),card_range]; omega
      count := by
        rw [card_insert_of_notMem (by simp),card_sdiff_of_subset (range_mono (by omega)),
          card_range,card_range]
        omega
      degree := by rw [card_erase_of_mem (by simp),card_range]; omega
      small := fun i hi => mem_erase.mpr ⟨(mem_erase.mp hi).1,
        range_mono (by omega) (mem_erase.mp hi).2⟩
      sides := by rw [disjoint_left]; simp only [mem_insert,mem_erase,mem_sdiff,mem_range]; omega
      outside := by simp only [mem_union,mem_insert,mem_erase,mem_sdiff,mem_range]; omega
      all := by ext i; simp only [mem_insert,mem_union,mem_erase,mem_sdiff,mem_range]; omega
      pos, gap, many }
  have full (i) (hi : i ≤ s) : rows g i = range i := by
    ext j
    simp only [g,rows,mem_filter,adjacent,mem_insert,mem_erase,mem_sdiff,mem_range]
    omega
  have late (i) (hi : s < i) (lt : i < s+r) : i ∈ exposed g := by
    simp only [g,exposed,mem_filter,mem_insert,mem_erase,mem_sdiff,mem_range]
    refine ⟨by omega, fun _ _ => by omega⟩
  have ma : MA (s+r+1) (rows g) := by
    refine ⟨fun _ _ => filter_subset _ _,?_⟩
    intro i j ij hj
    by_cases early : i ≤ s
    · rw [full i early,card_range]
      exact prev_le _ _ _
    rw [whole g (late i (by omega) (by omega))]
    apply card_le_card
    intro x hx
    have := (mem_inter.mp hx).1
    simp only [g,rows,mem_filter,adjacent,mem_insert,mem_erase,mem_sdiff,mem_range] at this ⊢
    omega
  refine ⟨g,ma,le_antisymm ?_ (scarce g ma)⟩
  have lt : exposed g ⊂ g.outer := by
    apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
    obtain ⟨i,hi⟩ := core_nonempty g
    exact ⟨0,mem_insert_self _ _,fun h => Nat.not_lt_zero _ ((mem_filter.mp h).2 _ hi)⟩
  have := (card_lt_card lt).trans_eq g.count
  omega

end AlgorithmAnalysis.Repair.Split
