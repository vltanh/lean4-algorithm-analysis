module
public import AlgorithmAnalysis.Graphs.Forests.RootedArcs

/-!
# A decreasing potential for adding tight arcs

Adding arcs can only coarsen the strong components. Each new source
component contains an old source component. When a source gains an
incoming arc, either components merge or the source count falls.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Finset Condensation
variable {n m : ℕ}

def parts (G : EdgeArray n m) (P : Mask m) := (splitGraph (arcs G P)).value

def groups (G : EdgeArray n m) (P : Mask m) :=
  univ.filter (fun v => (parts G P).root v = v)

def sources (G : EdgeArray n m) (P : Mask m) :=
  (groups G P).filter fun v =>
    ∀ e, P e → (parts G P).root (G.y e) = v → (parts G P).root (G.x e) = v

def potential (G : EdgeArray n m) (P : Mask m) :=
  (groups G P).card + (sources G P).card

variable {G : EdgeArray n m} {P Q : Mask m} {u v : Fin n}

theorem parts_spec (G : EdgeArray n m) (P : Mask m) :
    Correct (arcs G P) (parts G P) := (splitGraph_spec _).2

theorem group_iff (G : EdgeArray n m) (P : Mask m) (v : Fin n) :
    v ∈ groups G P ↔ (parts G P).root v = v := by simp [groups]

theorem root_group (G : EdgeArray n m) (P : Mask m) (v : Fin n) :
    (parts G P).root v ∈ groups G P :=
  (group_iff _ _ _).mpr ((parts_spec G P).fixed v)

theorem arc_order {e : Fin m} (he : P e)
    (ne : (parts G P).root (G.x e) ≠ (parts G P).root (G.y e)) :
    pos (parts G P) ((parts G P).root (G.x e)) <
      pos (parts G P) ((parts G P).root (G.y e)) := by
  apply (parts_spec _ _).increases _ _ _ ne.symm
  exact (project_iff _ _ _ _).mpr ⟨_,_,(arc_iff _ _ _ _).mpr ⟨_,he,rfl,rfl⟩,rfl,rfl⟩

theorem source_path (G : EdgeArray n m) (P : Mask m) (y : Fin n) :
    ∃ x ∈ sources G P, Reaches G P x y := by
  by_cases h : (parts G P).root y ∈ sources G P
  · exact ⟨_,h,(parts_spec _ _).back _⟩
  have nn : ¬ ∀ e, P e → (parts G P).root (G.y e) = (parts G P).root y →
      (parts G P).root (G.x e) = (parts G P).root y :=
    fun H => h (mem_filter.mpr ⟨root_group _ _ _,H⟩)
  push Not at nn
  obtain ⟨e,he,eq,diff⟩ := nn
  have lt : pos (parts G P) ((parts G P).root (G.x e)) <
      pos (parts G P) ((parts G P).root y) := by
    rw [← eq]
    exact arc_order he (by rwa [eq])
  obtain ⟨x,hx,p⟩ := source_path G P (G.x e)
  exact ⟨x,hx,(move p he).append (((parts_spec _ _).same _ _).mp eq).1⟩
termination_by pos (parts G P) ((parts G P).root y)

theorem stays (src : v ∈ sources G P) (p : Reaches G P u v) :
    (parts G P).root u = v := by
  have back (i : Fin n) (w : Reaches G P u i) (eq : (parts G P).root i = v) :
      (parts G P).root u = v := by
    induction w with
    | root => exact eq
    | step _ arc ih =>
      obtain ⟨e,he,rfl,rfl⟩ := (arc_iff _ _ _ _).mp arc
      exact ih ((mem_filter.mp src).2 e he eq)
  exact back v p ((group_iff _ _ _).mp (mem_filter.mp src).1)

theorem roots_coarsen (inc : ∀ e, P e → Q e) (v : Fin n) :
    (parts G Q).root ((parts G P).root v) = (parts G Q).root v :=
  ((parts_spec G Q).same _ _).mpr
    ⟨lift ((parts_spec _ _).back _) inc,lift ((parts_spec _ _).forward _) inc⟩

theorem groups_sub (inc : ∀ e, P e → Q e) :
    groups G Q ⊆ (groups G P).image (parts G Q).root := by
  intro v hv
  exact mem_image.mpr ⟨_,root_group G P v,
    (roots_coarsen inc v).trans ((group_iff _ _ _).mp hv)⟩

theorem sources_sub (inc : ∀ e, P e → Q e) :
    sources G Q ⊆ (sources G P).image (parts G Q).root := by
  intro v hv
  obtain ⟨x,hx,path⟩ := source_path G P v
  exact mem_image.mpr ⟨x,hx,stays hv (lift path inc)⟩

theorem decreases (inc : ∀ e, P e → Q e) (src : v ∈ sources G P) {e : Fin m}
    (hit : Q e) (outside : (parts G P).root (G.x e) ≠ v)
    (inside : (parts G P).root (G.y e) = v) : potential G Q < potential G P := by
  have groups_le := card_le_card (groups_sub (G := G) inc)
  have source_le := card_le_card (sources_sub (G := G) inc)
  have g := card_image_le (f := (parts G Q).root) (s := groups G P)
  have s := card_image_le (f := (parts G Q).root) (s := sources G P)
  by_cases same : (parts G Q).root (G.x e) = (parts G Q).root (G.y e)
  · have ne : ((groups G P).image (parts G Q).root).card ≠ (groups G P).card := by
      intro eq
      have bad := card_image_iff.mp eq (root_group G P (G.x e)) (root_group G P (G.y e))
        (by rw [roots_coarsen inc,roots_coarsen inc,same])
      exact outside (bad.trans inside)
    unfold potential
    omega
  · have loss : sources G Q ⊂ (sources G P).image (parts G Q).root := by
      apply (ssubset_iff_of_subset (sources_sub inc)).mpr
      refine ⟨(parts G Q).root (G.y e),mem_image.mpr
        ⟨v,src,by rw [← inside,roots_coarsen inc]⟩,?_⟩
      intro h
      exact same ((mem_filter.mp h).2 e hit rfl)
    have := card_lt_card loss
    unfold potential
    omega

theorem potential_bounds (G : EdgeArray n m) (P : Mask m) (r : Fin n) :
    0 < potential G P ∧ potential G P ≤ 2*n := by
  have g := (groups G P).card_le_univ
  have s := (sources G P).card_le_univ
  have pos := card_pos.mpr ⟨_,root_group G P r⟩
  rw [Fintype.card_fin] at g s
  unfold potential
  omega

end AlgorithmAnalysis.Arborescence
