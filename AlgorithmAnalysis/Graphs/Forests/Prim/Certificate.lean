module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation

@[expose] public section

/-! The cut invariant for maximum Prim. The proof is independent of the RAM. -/
namespace AlgorithmAnalysis.Prim
open Finset Function

structure Network where
  n : ℕ
  adj : ℕ → List ℕ
  dst : ℕ → ℕ
  wt : ℕ → ℝ
  low : ℝ
  valid : ∀ x, x < n → ∀ i ∈ adj x, dst i < n ∧ low < wt i
  rev : ∀ x, x < n → ∀ i ∈ adj x, ∃ j ∈ adj (dst i), dst j = x ∧ wt j = wt i

namespace Network
variable (G : Network)
def edge (x y : ℕ) (w : ℝ) := x < G.n ∧ ∃ i ∈ G.adj x, G.dst i = y ∧ G.wt i = w
def done (X : Finset ℕ) (x : ℕ) := x < G.n ∧ x ∉ X
def work (X : Finset ℕ) := ∑ x ∈ X, (G.adj x).length
def m := G.work (range G.n)
variable {G} {x y : ℕ} {w : ℝ}
theorem edge.valid (h : G.edge x y w) : y < G.n ∧ G.low < w := by
  obtain ⟨hx, i, hi, rfl, rfl⟩ := h
  exact G.valid _ hx _ hi
theorem edge.symm (h : G.edge x y w) : G.edge y x w := by
  obtain ⟨hx, i, hi, rfl, rfl⟩ := h
  exact ⟨(G.valid _ hx _ hi).1, G.rev _ hx _ hi⟩
end Network

/-- An acyclic parent array which certifies every threshold cut simultaneously.
Only entries with label strictly larger than low denote forest edges. -/
structure Certificate (G : Network) (r : ℕ → ℝ) (p : ℕ → ℕ) : Prop where
  sound : ∀ y, y < G.n → r y = G.low ∨ G.edge (p y) y (r y)
  acyclic : ∃ d : ℕ → ℕ, ∀ y, y < G.n → G.low < r y → d y < d (p y)
  cuts : ∀ (a : ℝ) (f : ℕ → Prop), G.low < a →
    (∀ y, y < G.n → a ≤ r y → f (p y) = f y) →
    ∀ u v w, G.edge u v w → a ≤ w → f u = f v

/-- At a threshold, if the chosen edges respect a coloring, all settled
edges respect it and all sources on the live frontier agree. -/
structure Ready (G : Network) (X : Finset ℕ) (r : ℕ → ℝ) (p : ℕ → ℕ) : Prop where
  sub : ∀ y ∈ X, y < G.n
  src : ∀ y, y < G.n → r y = G.low ∨ G.done X (p y) ∧ G.edge (p y) y (r y)
  bound : ∀ u v w, G.done X u → v ∈ X → G.edge u v w → w ≤ r v
  order : ∃ d : ℕ → ℕ, ∀ y, G.done X y →
    X.card < d y ∧ (G.low < r y → d y < d (p y))
  colors : ∀ (a : ℝ) (f : ℕ → Prop), G.low < a →
    (∀ y, G.done X y → a ≤ r y → f (p y) = f y) →
    (∀ u v w, G.done X u → G.done X v → G.edge u v w → a ≤ w → f u = f v) ∧
    ∃ c : Prop, ∀ u v w, G.done X u → v ∈ X → G.edge u v w → a ≤ w → f u = c

/-- Contract of relaxing the adjacency list of x into the remaining queue Y. -/
structure Relaxed (G : Network) (x : ℕ) (Y : Finset ℕ)
    (r : ℕ → ℝ) (p : ℕ → ℕ) (s : ℕ → ℝ) (q : ℕ → ℕ) : Prop where
  mono : ∀ y, r y ≤ s y
  change : ∀ y, (s y = r y ∧ q y = p y) ∨
    (y ∈ Y ∧ q y = x ∧ G.edge x y (s y))
  upper : ∀ y w, y ∈ Y → G.edge x y w → w ≤ s y

variable {G : Network} {X : Finset ℕ} {r s : ℕ → ℝ} {p q : ℕ → ℕ} {x : ℕ}

theorem start (h : ∀ y, y < G.n → r y = G.low) : Ready G (range G.n) r p := by
  have none : ∀ y, ¬ G.done (range G.n) y := fun _ hy => hy.2 (mem_range.mpr hy.1)
  exact ⟨fun _ hy => mem_range.mp hy, fun y hy => .inl (h y hy),
    fun u _ _ hu => (none u hu).elim, ⟨id, fun y hy => (none y hy).elim⟩,
    fun _ _ _ _ => ⟨fun u _ _ hu => (none u hu).elim, False,
      fun u _ _ hu => (none u hu).elim⟩⟩

theorem Ready.step (H : Ready G X r p) (hx : x ∈ X) (best : ∀ y ∈ X, r y ≤ r x)
    (R : Relaxed G x (X.erase x) r p s q) : Ready G (X.erase x) s q := by
  have Xx := H.sub x hx
  have xd : G.done (X.erase x) x := ⟨Xx, notMem_erase _ _⟩
  have old (u) (h : G.done X u) : G.done (X.erase x) u :=
    ⟨h.1, fun he => h.2 (mem_of_mem_erase he)⟩
  have split (u) (h : G.done (X.erase x) u) : u = x ∨ G.done X u := by
    by_cases e : u = x
    · exact Or.inl e
    exact Or.inr ⟨h.1, fun hu => h.2 (mem_erase.mpr ⟨e, hu⟩)⟩
  have keep (u) (h : G.done (X.erase x) u) : s u = r u ∧ q u = p u :=
    (R.change u).resolve_right fun a => h.2 a.1
  have src (y) (hy : y < G.n) (h : G.low < r y) : G.done X (p y) ∧ G.edge (p y) y (r y) :=
    (H.src y hy).resolve_left h.ne'
  refine ⟨fun y hy => H.sub y (mem_of_mem_erase hy), ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases R.change y with ⟨a,b⟩ | ⟨_,b,e⟩
    · rw [a,b]
      exact (H.src y hy).imp id fun z => ⟨old _ z.1, z.2⟩
    · rw [b]
      exact .inr ⟨xd,e⟩
  · intro u v w hu hv he
    rcases split _ hu with rfl | uo
    · exact R.upper v w hv he
    exact (H.bound u v w uo (mem_of_mem_erase hv) he).trans (R.mono v)
  · obtain ⟨d,hd⟩ := H.order
    have lt := card_erase_lt_of_mem hx
    refine ⟨update d x X.card, fun y hy => ?_⟩
    rw [(keep _ hy).1, (keep _ hy).2]
    rcases split _ hy with rfl | ho
    · rw [update_self]
      refine ⟨lt, fun hr => ?_⟩
      have hp := (src y Xx hr).1
      rw [update_of_ne (ne_of_mem_of_not_mem hx hp.2).symm]
      exact (hd _ hp).1
    · rw [update_of_ne (ne_of_mem_of_not_mem hx ho.2).symm]
      refine ⟨lt.trans (hd _ ho).1, fun hr => ?_⟩
      have hp := (src y hy.1 hr).1
      rw [update_of_ne (ne_of_mem_of_not_mem hx hp.2).symm]
      exact (hd _ ho).2 hr
  · intro a f ha hf
    have sel (y) (hy : G.done (X.erase x) y) (hr : a ≤ r y) : f (p y) = f y := by
      rw [← (keep y hy).2]
      exact hf y hy (hr.trans (R.mono y))
    obtain ⟨inside,c,front⟩ := H.colors a f ha (fun y hy => sel y (old y hy))
    have same (u v w) (hu : G.done X u) (hv : v ∈ X) (e : G.edge u v w)
        (hw : a ≤ w) : f u = f x := by
      have ax := (hw.trans (H.bound _ _ _ hu hv e)).trans (best v hv)
      obtain ⟨hp,ep⟩ := src x Xx (ha.trans_le ax)
      exact (front _ _ _ hu hv e hw).trans
        ((front _ _ _ hp hx ep ax).symm.trans (sel _ xd ax))
    constructor
    · intro u v w hu hv he hw
      rcases split u hu with rfl | uo <;> rcases split v hv with rfl | vo
      · rfl
      · exact (same _ _ _ vo hx he.symm hw).symm
      · exact same _ _ _ uo hx he hw
      · exact inside _ _ _ uo vo he hw
    · refine ⟨f x, fun u v w hu hv he hw => ?_⟩
      rcases split u hu with rfl | uo
      · rfl
      exact same _ _ _ uo (mem_of_mem_erase hv) he hw

theorem Ready.finish (H : Ready G ∅ r p) : Certificate G r p := by
  have hd (u) (hu : u < G.n) : G.done ∅ u := ⟨hu,notMem_empty _⟩
  obtain ⟨d,o⟩ := H.order
  refine ⟨fun y hy => (H.src _ hy).imp id And.right, ⟨d,fun y hy => (o y (hd y hy)).2⟩,
    fun a f ha hf u v w he hw => ?_⟩
  exact (H.colors a f ha (fun y hy => hf y hy.1)).1 _ _ _ (hd u he.1) (hd v he.valid.1) he hw

end AlgorithmAnalysis.Prim
