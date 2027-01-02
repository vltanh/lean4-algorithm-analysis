module
public import AlgorithmAnalysis.Graphs.EdgeArray
public import AlgorithmAnalysis.Graphs.Traversal.Condensation
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Directed spanning subgraphs

An edge mask retains individual arcs of a directed multigraph. A rooted
tree reaches every vertex, has no edge into the root and uses at most
one edge per head. With strictly positive weights, a minimum weight
rooted spanning subgraph must have these properties.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Finset Search
variable {n m : ℕ}

abbrev Mask (m : ℕ) := Fin m → Bool
abbrev Cost (m : ℕ) := Fin m → ℤ

def support (P : Mask m) := univ.filter (fun i => P i)
def arcs (G : EdgeArray n m) (P : Mask m) :=
  ((List.finRange m).filter P).map fun i => (G.x i,G.y i)

abbrev Reaches (G : EdgeArray n m) (P : Mask m) (s t : Fin n) :=
  Path (Condensation.adj (arcs G P)) s t

def Spans (G : EdgeArray n m) (r : Fin n) (P : Mask m) :=
  ∀ v, Reaches G P r v

structure Tree (G : EdgeArray n m) (r : Fin n) (P : Mask m) : Prop where
  paths : Spans G r P
  root : ∀ e, P e → G.y e ≠ r
  unique : ∀ e i, P e → P i → G.y e = G.y i → e = i

def bill (w : Cost m) (P : Mask m) := ∑ e, if P e then w e else 0

def Minimum (G : EdgeArray n m) (r : Fin n) (P : Mask m) :=
  Tree G r P ∧ ∀ Q, Tree G r Q → bill G.w P ≤ bill G.w Q

def Cheapest (G : EdgeArray n m) (r : Fin n) (w : Cost m) (P : Mask m) :=
  Spans G r P ∧ ∀ Q, Spans G r Q → bill w P ≤ bill w Q

def avoid (P bad : Mask m) : Mask m := fun e => P e && !bad e

variable {G : EdgeArray n m} {s t r : Fin n} {P Q bad : Mask m} {e i : Fin m}
  {w : Cost m}

theorem arcs_length (G : EdgeArray n m) (P : Mask m) : (arcs G P).length ≤ m := by
  simpa [arcs] using List.length_filter_le P (List.finRange m)

theorem arc_iff (G : EdgeArray n m) (P : Mask m) (s t : Fin n) :
    t ∈ Condensation.adj (arcs G P) s ↔ ∃ e, P e ∧ G.x e = s ∧ G.y e = t := by
  simp [Condensation.adj_iff,arcs]

theorem move (p : Reaches G P s (G.x e)) (h : P e) :
    Reaches G P s (G.y e) := p.step ((arc_iff _ _ _ _).mpr ⟨e,h,rfl,rfl⟩)

theorem lift (p : Reaches G P s t) (inc : ∀ e, P e → Q e) : Reaches G Q s t := by
  induction p with
  | root => exact .root
  | step _ h ih =>
    obtain ⟨e,he,rfl,rfl⟩ := (arc_iff _ _ _ _).mp h
    exact move ih (inc e he)

theorem Spans.rewire (h : Spans G r P)
    (detour : ∀ e, P e → Q e ∨ Reaches G Q r (G.y e)) : Spans G r Q := by
  intro v
  have p := h v
  induction p with
  | root => exact .root
  | step _ edge ih =>
    obtain ⟨e,he,rfl,rfl⟩ := (arc_iff _ _ _ _).mp edge
    exact (detour _ he).elim (move ih) id

/-- Choose a first entrance into a set, keeping a path to the tail
that avoids every forbidden arc. -/
theorem first_hit (h : Spans G r P) (X : Mask n) (outside : ¬ X r) (inside : ∃ v, X v)
    (barrier : ∀ i, X (G.y i) → X (G.x i) ∨ bad i) :
    ∃ i, P i ∧ bad i ∧ Reaches G (avoid P bad) r (G.x i) := by
  obtain ⟨v,hv⟩ := inside
  by_contra no
  have walk (y : Fin n) (p : Reaches G P r y) :
      Reaches G (avoid P bad) r y ∧ ¬ X y := by
    induction p with
    | root => exact ⟨.root,outside⟩
    | step _ edge ih =>
      obtain ⟨a,ha,rfl,rfl⟩ := (arc_iff _ _ _ _).mp edge
      have clear : ¬ bad a := fun hit => no ⟨a,ha,hit,ih.1⟩
      exact ⟨move ih.1 (show avoid P bad a by simp [avoid,ha,clear]),
        fun hit => clear ((barrier _ hit).resolve_left ih.2)⟩
  exact (walk v (h v)).2 hv

theorem Tree.incoming (t : Tree G r P) (v : Fin n) (h : v ≠ r) :
    ∃! i, P i ∧ G.y i = v := by
  cases t.paths v with
  | root => contradiction
  | step _ e =>
    obtain ⟨i,hi,_,rfl⟩ := (arc_iff _ _ _ _).mp e
    exact ⟨i,⟨hi,rfl⟩,fun j hj => t.unique j i hj.1 hi hj.2⟩

theorem Tree.size (t : Tree G r P) : (support P).card + 1 = n := by
  have full : insert r ((support P).image G.y) = univ := by
    apply eq_univ_of_forall
    intro v
    by_cases h : v = r
    · simp [h]
    obtain ⟨i,⟨hi,rfl⟩,_⟩ := t.incoming v h
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩))
  have out : r ∉ (support P).image G.y := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact t.root _ (mem_filter.mp hi).2 eq
  have inj : Set.InjOn G.y (support P) :=
    fun i hi j hj => t.unique i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have size := congrArg Finset.card full
  rwa [card_insert_of_notMem out,card_image_iff.mpr inj,card_univ,Fintype.card_fin] at size

def drop (P : Mask m) (e : Fin m) : Mask m := fun i => P i && i != e

theorem Cheapest.essential (h : Cheapest G r w P) (pos : ∀ i, 0 < w i) (he : P e) :
    ¬ Reaches G (drop P e) r (G.y e) := by
  intro path
  have spans : Spans G r (drop P e) := by
    apply h.1.rewire
    intro i hi
    by_cases eq : i = e
    · exact .inr (eq.symm ▸ path)
    · exact .inl (by simp [drop,hi,eq])
  apply not_lt.mpr (h.2 _ spans)
  apply sum_lt_sum
  · intro i _
    by_cases eq : i = e
    · subst i
      simp [drop,he,(pos e).le]
    · simp [drop,eq]
  · exact ⟨e,mem_univ _,by simp [drop,he,pos e]⟩

theorem Cheapest.tree (h : Cheapest G r w P) (pos : ∀ i, 0 < w i) : Tree G r P := by
  have root (e) (he : P e) : G.y e ≠ r :=
    fun eq => h.essential pos he (by rw [eq]; exact .root)
  refine ⟨h.1,root,?_⟩
  intro i j hi hj eq
  let X (v : Fin n) := v == G.y i
  let bad (a : Fin m) := X (G.y a)
  obtain ⟨a,ha,hit,path⟩ := first_hit (bad := bad) h.1 X
    (by simp [X,(root i hi).symm]) ⟨G.y i,by simp [X]⟩ (fun _ t => .inr t)
  have dest : G.y a = G.y i := by simpa [bad,X] using hit
  have force (b) (hb : P b) (endpt : G.y b = G.y i) : b = a := by
    by_contra ne
    apply h.essential pos hb
    rw [endpt,← dest]
    apply move (e := a) _ (by simp [drop,ha,Ne.symm ne])
    apply lift path
    intro k hk
    by_cases kb : k = b
    · subst k
      simp [avoid,bad,X,endpt] at hk
    · simp [drop,kb,(Bool.and_eq_true _ _).mp hk |>.1]
  exact (force i hi rfl).trans (force j hj eq.symm).symm

@[macro_inline] def shifted (w : Cost m) (b : ℤ) := cache (fun i => w i + b)

theorem shift_bill (w : Cost m) (P : Mask m) (b : ℤ) :
    bill (shifted w b) P = bill w P + (support P).card • b := by
  simp only [bill,shifted,cache_at]
  rw [← sum_filter,← sum_filter,sum_add_distrib,sum_const]
  rfl

theorem Cheapest.minimum {b : ℤ} (h : Cheapest G r (shifted G.w b) P)
    (pos : ∀ i, 0 < shifted G.w b i) : Minimum G r P := by
  have t := h.tree pos
  refine ⟨t,fun Q q => ?_⟩
  have le := h.2 Q q.paths
  have eq : (support P).card = (support Q).card := by have := t.size; have := q.size; omega
  rw [shift_bill,shift_bill,eq] at le
  exact le_of_add_le_add_right le

end AlgorithmAnalysis.Arborescence
