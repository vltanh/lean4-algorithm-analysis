module
public import AlgorithmAnalysis.Graphs.Forests.SourceComponents
public import AlgorithmAnalysis.Core.Eliminate
public import AlgorithmAnalysis.Graphs.Traversal.ArcSelect

/-!
# Finding a source of the tight subgraph

On arcs of zero reduced cost, mark each component receiving a crossing
arc. A remaining source that omits the root needs an incoming arc.
Otherwise the root reaches every vertex along tight arcs.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Measured Finset Condensation
variable {n m : ℕ}

inductive Work | vertex | stack | arc | inspect

def tight (w : Cost m) : Mask m := fun i => w i == 0
def side (q : Partition n) (v : Fin n) : Mask n := fun x => q.root x == v
def enters (G : EdgeArray n m) (X : Mask n) : Mask m :=
  fun e => !X (G.x e) && X (G.y e)

def Source (G : EdgeArray n m) (r : Fin n) (w : Cost m) (X : Mask n) :=
  ∃ v ∈ sources G (tight w), (parts G (tight w)).root r ≠ v ∧
    X = side (parts G (tight w)) v

def mark (G : EdgeArray n m) (P : Mask m) (q : Partition n) :
    List (Fin m) → Measured Work (Mask n)
  | [] => Measured.pure (fun _ => false)
  | i :: l =>
    (mark G P q l).bind fun b =>
      tick Work (if P i && (q.root (G.x i) != q.root (G.y i))
        then Function.update b (q.root (G.y i)) true else b)

def test (q : Partition n) (r : Fin n) (b : Mask n) (v : Fin n) :=
  q.root v == v && q.root r != v && !b v

def select (G : EdgeArray n m) (r : Fin n) (w : Cost m) :=
  ((splitGraph (arcs G (tight w))).reprice Work 1).bind fun q =>
    (mark G (tight w) q (List.finRange m)).bind fun b =>
      (first? Work (test q r b) (List.finRange n)).map (Option.map (side q))

def Selection (G : EdgeArray n m) (r : Fin n) (w : Cost m) : Option (Mask n) → Prop
  | some X => Source G r w X
  | none => Spans G r (tight w)

variable {G : EdgeArray n m} {r : Fin n} {P : Mask m} {w : Cost m} {X : Mask n}

theorem mark_spec (G : EdgeArray n m) (P : Mask m) (q : Partition n) (l : List (Fin m)) :
    (mark G P q l).cost = l.length ∧ ∀ v, (mark G P q l).value v = false ↔
      ∀ i ∈ l, P i → q.root (G.y i) = v → q.root (G.x i) = v := by
  induction l with
  | nil => simp [mark,Measured.pure]
  | cons i l ih =>
    simp only [mark,Measured.bind,tick,ih.1,List.length_cons,true_and]
    intro v
    by_cases eq : q.root (G.y i) = v
    · subst v
      simp
      split <;> simp_all
    · have ne := Ne.symm eq
      split <;> simp [ne,ih.2,eq]

theorem test_spec (G : EdgeArray n m) (P : Mask m) (r v : Fin n) :
    test (parts G P) r (mark G P (parts G P) (List.finRange m)).value v ↔
      v ∈ sources G P ∧ (parts G P).root r ≠ v := by
  simp [test,(mark_spec _ _ _ _).2,sources,groups]
  tauto

theorem select_spec (G : EdgeArray n m) (r : Fin n) (w : Cost m) :
    (select G r w).Ensures (5*n+5*m) (Selection G r w) := by
  let q := parts G (tight w)
  let b := (mark G (tight w) q (List.finRange m)).value
  have z := first_spec Work (test q r b) (List.finRange n)
  constructor
  · have h := z.1
    rw [List.length_finRange] at h
    have := arcs_length G (tight w)
    simp only [select,Measured.bind,Measured.map,Measured.reprice,one_mul,
      (splitGraph_spec _).1,(mark_spec _ _ _ _).1,List.length_finRange]
    unfold b q parts at h
    omega
  · change Selection G r w ((first? Work (test q r b) (List.finRange n)).value.map (side q))
    rw [z.2]
    cases e : (List.finRange n).find? (test q r b) with
    | none =>
      intro y
      obtain ⟨x,hx,p⟩ := source_path G (tight w) y
      have eq : q.root r = x := by
        by_contra bad
        exact List.find?_eq_none.mp e x (List.mem_finRange _) ((test_spec G _ _ _).mpr ⟨hx,bad⟩)
      have path := (parts_spec G (tight w)).forward r
      change Reaches G (tight w) r (q.root r) at path
      rw [eq] at path
      exact path.append p
    | some x =>
      obtain ⟨hx,out⟩ := (test_spec G (tight w) r x).mp (List.find?_some e)
      exact ⟨x,hx,out,rfl⟩

theorem Source.outside (h : Source G r w X) : ¬ X r := by
  obtain ⟨_,_,diff,rfl⟩ := h
  simp [side,diff]

theorem Source.inside (h : Source G r w X) : ∃ v, X v := by
  obtain ⟨v,hv,_,rfl⟩ := h
  exact ⟨v,by simp [side,(group_iff _ _ _).mp (mem_filter.mp hv).1]⟩

theorem Source.join (h : Source G r w X) {x y : Fin n} (hx : X x) (hy : X y) :
    Reaches G (tight w) x y := by
  obtain ⟨v,_,_,rfl⟩ := h
  simp [side] at hx hy
  exact (((parts_spec _ _).same _ _).mp (hx.trans hy.symm)).1

theorem Source.closed (h : Source G r w X) {e : Fin m} (z : tight w e) :
    ¬ enters G X e := by
  obtain ⟨_,hv,_,rfl⟩ := h
  simp [enters,side]
  exact fun ne hit => ne ((mem_filter.mp hv).2 e z hit)

theorem Source.entry (h : Source G r w X) (span : Spans G r P) :
    ∃ e, P e ∧ enters G X e ∧ Reaches G (avoid P (enters G X)) r (G.x e) := by
  apply first_hit span X h.outside h.inside
  intro i hi
  by_cases eq : X (G.x i)
  · exact .inl eq
  · exact .inr (by simp [enters,hi,eq])

end AlgorithmAnalysis.Arborescence
