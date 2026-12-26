module
public import AlgorithmAnalysis.Profile.Tests.Capped
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Profile.Systems.Certificates

/-!
# Result-dependent continuation costs

Outcomes are ordered only within the same returned value. A frontier
represents a relation, possibly infinite, when every maximal claim is
attained and every actual execution is covered. Sequential composition
combines only compatible pairs and then prunes the result.
-/

@[expose] public section
namespace AlgorithmAnalysis

variable {I α β γ : Type}

namespace Joint

instance : PartialOrder (Joint I α) where
  le x y := x.value = y.value ∧ x.cost ≤ y.cost
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1,h.2.trans g.2⟩
  le_antisymm x y h g := by
    cases x
    cases y
    exact congrArg₂ Joint.mk h.1 (le_antisymm h.2 g.2)

theorem le_iff (x y : Joint I α) :
    x ≤ y ↔ x.value = y.value ∧ x.cost ≤ y.cost := Iff.rfl

instance [DecidableEq α] [Fintype I] : DecidableLE (Joint I α) :=
  fun x y => decidable_of_iff _ (le_iff x y).symm

instance [DecidableEq α] [Fintype I] : DecidableEq (Joint I α) :=
  fun x y => decidable_of_iff _ (le_antisymm_iff (a := x) (b := y)).symm

def thenDo (x : Joint I α) (y : Joint I β) : Joint I β :=
  ⟨y.value,x.cost + y.cost⟩

theorem thenDo_mono {x x' : Joint I α} {y y' : Joint I β} (h : x ≤ x') (g : y ≤ y') :
    x.thenDo y ≤ x'.thenDo y' :=
  ⟨g.1,fun i => Nat.add_le_add (h.2 i) (g.2 i)⟩

theorem thenDo_assoc (x : Joint I α) (y : Joint I β) (z : Joint I γ) :
    (x.thenDo y).thenDo z = x.thenDo (y.thenDo z) := by
  simp [thenDo, add_assoc]

end Joint

namespace Profile
open Finset

abbrev Results (I α : Type) := Finset (Joint I α)
abbrev Semantics (I α : Type) := Joint I α → Prop

def RunsOf (A : Results I α) : Semantics I α := fun x => x ∈ A

def Follow (R : Semantics I α) (K : α → Semantics I β) : Semantics I β :=
  fun z => ∃ x y, R x ∧ K x.value y ∧ z = x.thenDo y

structure Summary (R : Semantics I α) (A : Results I α) : Prop where
  thin : Thin A
  upper : ∀ x, R x → ∃ y ∈ A, x ≤ y
  attained : ∀ x ∈ A, R x

variable {A B : Results I α} {R : Semantics I α} {K : α → Semantics I β}

theorem Summary.unique (a : Summary R A) (b : Summary R B) : A = B :=
  a.thin.unique b.thin (fun x hx => b.upper x (a.attained x hx))
    (fun x hx => a.upper x (b.attained x hx))

theorem Summary.post (h : Summary R A) {P : Joint I α → Prop}
    (closed : ∀ x y, x ≤ y → P y → P x) :
    (∀ x ∈ A, P x) ↔ ∀ x, R x → P x := by
  refine ⟨fun ok x r => ?_,fun ok x hx => ok x (h.attained _ hx)⟩
  obtain ⟨y,hy,le⟩ := h.upper _ r
  exact closed x y le (ok y hy)

/-- Result correctness and a budget depending on the result. -/
theorem Summary.ensures (h : Summary R A) (P : α → Prop) (b : α → I → ℕ) :
    (∀ x ∈ A, x.Ensures (b x.value) P) ↔ ∀ x, R x → x.Ensures (b x.value) P := by
  apply h.post
  intro x y le hy
  exact ⟨le.2.trans (le.1.symm ▸ hy.1),le.1.symm ▸ hy.2⟩

theorem Summary.nonempty (h : Summary R A) :
    A.Nonempty ↔ ∃ x, R x := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,h.attained _ hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := h.upper x hx
    exact ⟨y,hy⟩

theorem Summary.single (x : Joint I α) : Summary (fun y => y = x) {x} := by
  refine ⟨by simp [Thin],?_,fun _ hx => mem_singleton.mp hx⟩
  rintro _ rfl
  exact ⟨_,mem_singleton_self _,le_rfl⟩

theorem Summary.of_runs (a : Thin A) : Summary (RunsOf A) A :=
  ⟨a,Covered.refl _,fun _ h => h⟩

theorem Summary.mono {T : Semantics I α} (a : Summary R A) (b : Summary T B)
    (h : ∀ x, R x → ∃ y, T y ∧ x ≤ y) : Covered A B := by
  intro x hx
  obtain ⟨y,hy,le⟩ := h x (a.attained x hx)
  obtain ⟨z,hz,yz⟩ := b.upper _ hy
  exact ⟨z,hz,le.trans yz⟩

variable [Fintype I]

theorem summarize [DecidableEq α] (A : Results I α) : Summary (RunsOf A) (prune A) :=
  ⟨prune_thin _,prune_covers _,fun _ hx => prune_sub _ hx⟩

theorem Summary.choose [DecidableEq α] {T : Semantics I α}
    (h : Summary R A) (g : Summary T B) :
    Summary (fun z => R z ∨ T z) (prune (A ∪ B)) := by
  refine ⟨prune_thin _,?_,?_⟩
  · intro x hx
    have un : ∃ y ∈ A ∪ B, x ≤ y := by
      rcases hx with l|r
      · obtain ⟨y,hy,le⟩ := h.upper x l
        exact ⟨y,mem_union_left _ hy,le⟩
      · obtain ⟨y,hy,le⟩ := g.upper x r
        exact ⟨y,mem_union_right _ hy,le⟩
    obtain ⟨y,hy,le⟩ := un
    obtain ⟨z,hz,yz⟩ := prune_covers _ _ hy
    exact ⟨z,hz,le.trans yz⟩
  · intro y hy
    exact (mem_union.mp (prune_sub _ hy)).imp (h.attained _) (g.attained _)

def sequence [DecidableEq β] (A : Results I α) (f : α → Results I β) : Results I β :=
  prune (A.biUnion fun x => (f x.value).image x.thenDo)

theorem raw_sequence [DecidableEq β] (A : Results I α) (f : α → Results I β)
    (z : Joint I β) :
    z ∈ (A.biUnion fun x => (f x.value).image x.thenDo) ↔
      Follow (RunsOf A) (fun a => RunsOf (f a)) z := by
  simp only [mem_biUnion,mem_image,Follow,RunsOf]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨x,y,hx,hy,e.symm⟩
  · rintro ⟨x,y,hx,hy,e⟩
    exact ⟨x,hx,y,hy,e.symm⟩

theorem Summary.sequence [DecidableEq β] {f : α → Results I β}
    (h : Summary R A) (g : ∀ a, Summary (K a) (f a)) :
    Summary (Follow R K) (Profile.sequence A f) := by
  refine ⟨prune_thin _,?_,?_⟩
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    obtain ⟨u,hu,le⟩ := h.upper _ hx
    obtain ⟨v,hv,hi⟩ := (g x.value).upper _ hy
    have pair := (raw_sequence A f (u.thenDo v)).mpr ⟨u,v,hu,le.1 ▸ hv,rfl⟩
    obtain ⟨w,hw,up⟩ := prune_covers _ _ pair
    exact ⟨w,hw,(Joint.thenDo_mono le hi).trans up⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,e⟩ := (raw_sequence A f z).mp (prune_sub _ hz)
    exact ⟨x,y,h.attained _ hx,(g _).attained _ hy,e⟩

theorem Covered.sequence [DecidableEq β] {f g : α → Results I β}
    (h : Covered A B) (k : ∀ a, Covered (f a) (g a)) :
    Covered (Profile.sequence A f) (Profile.sequence B g) := by
  refine (prune_le _).trans ((h.bind ?_).trans (prune_covers _))
  intro x _ y _ le z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,wv⟩ := k _ _ hw
  exact ⟨_,mem_image_of_mem _ (show v ∈ g y.value from le.1 ▸ hv),Joint.thenDo_mono le wv⟩

theorem sequence_raw [DecidableEq β] (A : Results I α) (f : α → Results I β) :
    Summary (Follow (RunsOf A) (fun a => RunsOf (f a))) (sequence A f) := by
  unfold sequence
  have e : RunsOf (A.biUnion fun x => (f x.value).image x.thenDo) =
      Follow (RunsOf A) (fun a => RunsOf (f a)) := funext fun z => propext (raw_sequence A f z)
  rw [← e]
  exact summarize _

theorem thin_sequence [DecidableEq β] (A : Results I α) (f : α → Results I β) :
    Thin (sequence A f) := prune_thin _

theorem sequence_prune [DecidableEq α] [DecidableEq β] (A : Results I α) (f : α → Results I β) :
    sequence (prune A) f = sequence A f :=
  (thin_sequence _ _).unique (thin_sequence _ _)
    ((prune_le A).sequence fun a => Covered.refl (f a))
    ((prune_covers A).sequence fun a => Covered.refl (f a))

theorem sequence_prune_right [DecidableEq β] (A : Results I α) (f : α → Results I β) :
    sequence A (fun a => prune (f a)) = sequence A f :=
  (thin_sequence _ _).unique (thin_sequence _ _)
    ((Covered.refl A).sequence fun a => prune_le (f a))
    ((Covered.refl A).sequence fun a => prune_covers (f a))

theorem sequence_assoc [DecidableEq β] [DecidableEq γ] (A : Results I α)
    (f : α → Results I β) (g : β → Results I γ) :
    sequence (sequence A f) g = sequence A (fun x => sequence (f x) g) := by
  have law : Follow (Follow (RunsOf A) (fun a => RunsOf (f a))) (fun b => RunsOf (g b)) =
      Follow (RunsOf A) (fun a => Follow (RunsOf (f a)) (fun b => RunsOf (g b))) := by
    ext v
    constructor
    · rintro ⟨_,z,⟨x,y,hx,hy,rfl⟩,hz,rfl⟩
      exact ⟨x,y.thenDo z,hx,⟨y,z,hy,hz,rfl⟩,Joint.thenDo_assoc ..⟩
    · rintro ⟨x,_,hx,⟨y,z,hy,hz,rfl⟩,rfl⟩
      exact ⟨x.thenDo y,z,⟨x,y,hx,hy,rfl⟩,hz,(Joint.thenDo_assoc ..).symm⟩
  classical
  have left := (sequence_raw A f).sequence fun b => summarize (g b)
  rw [law,sequence_prune_right] at left
  have right := (summarize A).sequence fun a => sequence_raw (f a) g
  rw [sequence_prune] at right
  exact left.unique right

theorem sequence_pure [DecidableEq α] (A : Results I α) :
    sequence A (fun a => {Joint.pure a}) = prune A := by
  unfold sequence
  congr 1
  ext x
  simp [Joint.thenDo,Joint.pure]

theorem pure_sequence [DecidableEq β] (a : α) (f : α → Results I β) :
    sequence {Joint.pure a} f = prune (f a) := by
  unfold sequence
  congr 1
  ext x
  simp [Joint.thenDo,Joint.pure]

/-- A continuation that succeeds exactly on the specified return value. -/
def gate [DecidableEq α] (a x : α) : Results I Unit :=
  if x = a then {Joint.pure ()} else ∅

def reward (t : I → ℕ) (x : Joint I Unit) := cap t x.cost

theorem reward_mono (t : I → ℕ) : Monotone (reward t) :=
  fun _ _ le => cap_mono t le.2

/-- Testing a client by its worst capped price is complete for
result-sensitive comparison, even for arbitrary return types. -/
theorem contextual :
    Covered A B ↔ ∀ k : α → Results I Unit, ∀ t,
      score (reward t) (sequence A k) ≤ score (reward t) (sequence B k) := by
  classical
  constructor
  · intro h k t
    exact (h.sequence (fun a => Covered.refl (k a))).score_le _ (reward_mono _)
  · intro passes x hx
    have e := passes (gate x.value) x.cost
    unfold sequence at e
    rw [score_prune _ _ (reward_mono _),score_prune _ _ (reward_mono _)] at e
    have start : x.thenDo (Joint.pure ()) ∈
        A.biUnion (fun z => (gate x.value z.value).image z.thenDo) :=
      mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (by simp [gate])⟩
    obtain ⟨_,hz,le⟩ := (score_le_iff _).mp e _ start
    obtain ⟨y,v,hy,hv,rfl⟩ := (raw_sequence B (gate x.value) _).mp hz
    simp only [RunsOf,gate] at hv
    split at hv
    · next eq =>
      rw [mem_singleton.mp hv] at le
      simp only [reward,Joint.thenDo,Joint.pure,add_zero] at le
      exact ⟨y,hy,eq.symm,cap_eq.mp (le_antisymm (cap_le _ _) le)⟩
    · simp at hv

theorem contextual_eq (a : Thin A) (b : Thin B) :
    A = B ↔ ∀ k : α → Results I Unit, ∀ t,
      score (reward t) (sequence A k) = score (reward t) (sequence B k) :=
  ⟨by rintro rfl; simp, fun h => a.unique b
    (contextual.mpr fun k t => (h k t).le) (contextual.mpr fun k t => (h k t).ge)⟩

section Exits
variable {S : Type} [Fintype α] [DecidableEq α] (M : α → System S I)
  (table : α → System.Table S I) (s : S)

/-- Each result has its own predicate for acceptable exits. -/
def observing : Semantics I α := fun x => ∃ n, (M x.value).Run s n x.cost

def collect : Results I α :=
  univ.biUnion fun a => (table a s).image (Joint.mk a)

theorem mem_collect (x : Joint I α) :
    x ∈ collect table s ↔ x.cost ∈ table x.value s := by
  cases x
  simp [collect]

theorem collect_spec (h : ∀ a, (M a).Exact (table a)) :
    Summary (observing M s) (collect table s) := by
  constructor
  · rintro ⟨a,x⟩ hx ⟨b,y⟩ hy le
    obtain ⟨rfl,hi⟩ := Joint.le_iff _ _ |>.mp le
    exact congrArg (Joint.mk _) ((h _).thin s _ ((mem_collect ..).mp hx) _ ((mem_collect ..).mp hy) hi)
  · rintro ⟨a,x⟩ ⟨n,p⟩
    obtain ⟨y,hy,le⟩ := (h _).upper p
    exact ⟨⟨a,y⟩,(mem_collect ..).mpr hy,rfl,le⟩
  · exact fun _ hx => (h _).attained _ _ ((mem_collect ..).mp hx)

end Exits

/-- Apply a continuation returning no further data, then read a capped
price. Absence of a successful pair has score zero. -/
def observe (A : Results I α) (K : α → Finset (I → ℕ)) (t : I → ℕ) :=
  A.sup fun x => (K x.value).sup fun y => cap t (x.cost + y) + 1

theorem observe_le (A : Results I α) (K : α → Finset (I → ℕ)) (t : I → ℕ) (r : ℕ) :
    observe A K t ≤ r ↔ ∀ x ∈ A, ∀ y ∈ K x.value, cap t (x.cost+y) + 1 ≤ r := by
  simp only [observe,Finset.sup_le_iff]

theorem observe_eq (A : Results I α) (k : α → Results I Unit) (t : I → ℕ) :
    observe A (fun a => (k a).image Joint.cost) t = score (reward t) (sequence A k) := by
  apply le_antisymm_iff.mpr
  rw [sequence,score_prune _ _ (reward_mono _)]
  constructor
  · apply (observe_le ..).mpr
    intro x hx _ hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact le_sup (f := fun z => reward t z + 1)
      ((raw_sequence A k (x.thenDo v)).mpr ⟨x,v,hx,hv,rfl⟩)
  · apply Finset.sup_le
    intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (raw_sequence A k z).mp hz
    exact (observe_le _ _ _ _).mp le_rfl x hx _ (mem_image_of_mem Joint.cost hy)

theorem contextual_raw :
    Covered A B ↔ ∀ K : α → Finset (I → ℕ), ∀ t, observe A K t ≤ observe B K t := by
  constructor
  · intro h K t
    apply (observe_le ..).mpr
    intro x hx v hv
    obtain ⟨y,hy,le⟩ := h _ hx
    have bound := (observe_le B K t _).mp le_rfl y hy v (le.1 ▸ hv)
    exact (Nat.succ_le_succ (cap_mono t (show x.cost + v ≤ y.cost + v from
      fun i => Nat.add_le_add_right (le.2 i) _))).trans bound
  · intro h
    refine contextual.mpr fun k t => ?_
    rw [← observe_eq,← observe_eq]
    exact h _ t

end Profile
end AlgorithmAnalysis
