module
public import AlgorithmAnalysis.Profile.Tests.Chains

/-!
# Scalar observations of finite outcome sets

A score sees a set through its maximum. The empty observation is below every
nonempty observation. A probe exposes a point when every outcome scoring at
least as highly dominates that point. One probe can expose only a chain.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
variable {P : Type} [PartialOrder P] {U A B : Finset P} {k : ℕ}

def score (f : P → ℕ) (A : Finset P) := A.sup fun x => f x + 1

omit [PartialOrder P] in
theorem score_le_iff (f : P → ℕ) :
    score f A ≤ score f B ↔ ∀ x ∈ A, ∃ y ∈ B, f x ≤ f y := by
  unfold score
  constructor
  · intro h x hx
    have q := (Finset.le_sup (f := fun i => f i + 1) hx).trans h
    by_cases ne : B.Nonempty
    · obtain ⟨y,hy,e⟩ := B.exists_mem_eq_sup ne (fun i => f i + 1)
      exact ⟨y,hy,Nat.add_le_add_iff_right.mp (q.trans_eq e)⟩
    rw [not_nonempty_iff_eq_empty.mp ne] at q
    simp at q
  · intro h
    apply Finset.sup_le
    intro x hx
    obtain ⟨y,hy,e⟩ := h x hx
    exact le_trans (Nat.add_le_add_right e 1) (Finset.le_sup (f := fun i => f i + 1) hy)

theorem Covered.score_le (h : Covered A B) (f : P → ℕ) (m : Monotone f) :
    score f A ≤ score f B := by
  apply (score_le_iff f).mpr
  intro x hx
  obtain ⟨y,hy,e⟩ := h x hx
  exact ⟨y,hy,m e⟩

theorem score_prune [DecidableLE P] (A : Finset P) (f : P → ℕ) (m : Monotone f) :
    score f (prune A) = score f A :=
  le_antisymm ((prune_le A).score_le _ m) ((prune_covers A).score_le _ m)

def Exposes (U : Finset P) (f : P → ℕ) (x : P) :=
  ∀ y ∈ U, f x ≤ f y → x ≤ y

def Tests (F : Fin k → P → ℕ) (A B : Finset P) :=
  ∀ i, score (F i) A ≤ score (F i) B

def Adequate (U : Finset P) (F : Fin k → P → ℕ) :=
  ∀ A ⊆ U, ∀ B ⊆ U, Tests F A B ↔ Covered A B

def Supports (U : Finset P) (K : (P → ℕ) → Prop) (k : ℕ) :=
  ∃ F : Fin k → P → ℕ, (∀ i, K (F i)) ∧ Adequate U F

theorem adequate_iff {F : Fin k → P → ℕ} (mono : ∀ i, Monotone (F i)) :
    Adequate U F ↔ ∀ x ∈ U, ∃ i, Exposes U (F i) x := by
  classical
  constructor
  · intro complete x hx
    let B := U.filter fun y => ¬ x ≤ y
    have bad : ¬ Covered {x} B := by
      intro cov
      obtain ⟨y,hy,e⟩ := cov x (mem_singleton_self _)
      exact (mem_filter.mp hy).2 e
    by_contra none
    apply bad
    apply (complete {x} (singleton_subset_iff.mpr hx) B (filter_subset _ _)).mp
    intro i
    apply (score_le_iff _).mpr
    intro z hz
    rw [mem_singleton.mp hz]
    by_contra! no
    exact none ⟨i, fun y hy le => by
      by_contra ne
      exact (no y (mem_filter.mpr ⟨hy,ne⟩)).not_ge le⟩
  · intro all A a B b
    refine ⟨?_, fun h i => h.score_le _ (mono i)⟩
    intro passes x hx
    obtain ⟨i,ex⟩ := all x (a hx)
    obtain ⟨y,hy,le⟩ := (score_le_iff _).mp (passes i) x hx
    exact ⟨y,hy,ex y (b hy) le⟩

theorem exposed_chains {F : Fin k → P → ℕ} (h : ∀ x ∈ U, ∃ i, Exposes U (F i) x) :
    ∃ f, Chains U k f := by
  classical
  let tag x := if hx : x ∈ U then (h x hx).choose.val else k
  refine ⟨tag, fun x hx => by simpa only [tag,dite_eq_left hx] using (h x hx).choose.isLt, ?_⟩
  intro x hx y hy e
  have eq : (h x hx).choose = (h y hy).choose :=
    Fin.ext (by simpa only [tag,dite_eq_left hx,dite_eq_left hy] using e)
  have left := (h x hx).choose_spec
  rw [eq] at left
  rcases le_total (F (h y hy).choose x) (F (h y hy).choose y) with le|le
  · exact .inl (left _ hy le)
  · exact .inr ((h y hy).choose_spec _ hx le)

theorem Adequate.width {F : Fin k → P → ℕ} (h : Adequate U F)
    (m : ∀ i, Monotone (F i)) : WidthLE U k :=
  (chain_cover_iff _ _).mp (exposed_chains ((adequate_iff m).mp h))

def Line (S : Finset P) := ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

/-- A probe class exposing every chain attains the width lower bound. -/
theorem supports_iff {K : (P → ℕ) → Prop}
    (mono : ∀ f, K f → Monotone f)
    (line : ∀ S ⊆ U, Line S → ∃ f, K f ∧ ∀ x ∈ S, Exposes U f x) :
    Supports U K k ↔ WidthLE U k := by
  classical
  refine ⟨fun ⟨F,h,e⟩ => e.width fun i => mono _ (h i), ?_⟩
  intro w
  obtain ⟨f,h⟩ := (chain_cover_iff _ _).mpr w
  let S (i : Fin k) := U.filter (fun x => f x = i.val)
  have chain (i : Fin k) : Line (S i) := by
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact h.chain x a y c (b.trans d.symm)
  choose F c ok using fun i => line (S i) (filter_subset _ _) (chain i)
  refine ⟨F,c,(adequate_iff fun i => mono _ (c i)).mpr ?_⟩
  exact fun x hx => ⟨⟨f x, h.small x hx⟩, ok _ x (mem_filter.mpr ⟨hx,rfl⟩)⟩

def depth [DecidableLE P] (S : Finset P) (x : P) := (S.filter (· ≤ x)).card

theorem depth_mono [DecidableLE P] (S : Finset P) : Monotone (depth S) := by
  intro x y le
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,b.trans le⟩

theorem depth_exposes [DecidableLE P] {S : Finset P} (line : Line S) {x : P}
    (hx : x ∈ S) : Exposes U (depth S) x := by
  intro y _ hi
  by_contra no
  apply (not_lt.mpr hi)
  apply card_lt_card
  refine ⟨?_, fun sub => no (mem_filter.mp (sub (mem_filter.mpr ⟨hx,le_rfl⟩))).2⟩
  intro z hz
  obtain ⟨a,b⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨a,(line z a x hx).resolve_right fun l => no (l.trans b)⟩

theorem monotone_probes (U : Finset P) (k : ℕ) :
    Supports U Monotone k ↔ WidthLE U k := by
  classical
  exact supports_iff (fun _ h => h) (fun S _ l =>
    ⟨depth S, depth_mono _,fun _ hx => depth_exposes l hx⟩)

/-- With the left profile known, its own frontier is the optimal probe budget.
The competing profile need not lie in a predetermined finite universe. -/
theorem fixed_probes [DecidableLE P] (A : Finset P) (k : ℕ) :
    (∃ F : Fin k → P → ℕ, (∀ i, Monotone (F i)) ∧
      ∀ B, Tests F A B ↔ Covered A B) ↔ (prune A).card ≤ k := by
  classical
  constructor
  · rintro ⟨F,_,h⟩
    have expose (x) (hx : x ∈ prune A) : ∃ i, Exposes (prune A) (F i) x := by
      let B := A.erase x
      have bad : ¬Covered A B := by
        intro cov
        obtain ⟨y,hy,le⟩ := cov x (prune_sub _ hx)
        obtain ⟨ne,mem⟩ := mem_erase.mp hy
        exact ne (le_antisymm ((mem_prune.mp hx).2 _ mem le) le)
      by_contra none
      apply bad
      apply (h _).mp
      intro i
      apply (score_le_iff _).mpr
      intro z hz
      by_cases e : z = x
      · subst z
        by_contra! no
        exact none ⟨i,fun y hy le => by
          by_cases eq : y = x
          · exact eq.ge
          exact ((no y (mem_erase.mpr ⟨eq, prune_sub _ hy⟩)).not_ge le).elim⟩
      exact ⟨z,mem_erase.mpr ⟨e,hz⟩,le_rfl⟩
    obtain ⟨f,c⟩ := exposed_chains expose
    exact c.width _ Subset.rfl (prune_thin A)
  · intro bound
    have w : WidthLE (prune A) k := fun _ h _ => (card_le_card h).trans bound
    obtain ⟨f,c⟩ := (chain_cover_iff _ _).mpr w
    let S (i : Fin k) := (prune A).filter fun x => f x = i.val
    refine ⟨fun i => depth (S i), fun _ => depth_mono _, fun B =>
      ⟨?_,fun h _ => h.score_le _ (depth_mono _)⟩⟩
    intro ok
    apply (prune_covers A).trans
    intro x hx
    let i : Fin k := ⟨f x,c.small x hx⟩
    have single : S i = {x} := by
      ext z
      exact ⟨fun hz => mem_singleton.mpr (c.injective Subset.rfl (prune_thin A)
        (mem_filter.mp hz).1 hx (mem_filter.mp hz).2),
        fun hz => by rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨y,hy,le⟩ := (score_le_iff _).mp (ok i) x (prune_sub _ hx)
    change depth (S i) x ≤ depth (S i) y at le
    rw [single] at le
    exact ⟨y,hy,depth_exposes (by simp [Line]) (mem_singleton_self _) y hy le⟩

end AlgorithmAnalysis.Profile
