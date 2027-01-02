module
public import AlgorithmAnalysis.Graphs.Forests.TreeExchange
public import AlgorithmAnalysis.Graphs.Traversal.ArcSelect
public import AlgorithmAnalysis.Graphs.Traversal.Cost
public import AlgorithmAnalysis.Graphs.Traversal.Condensation

/-!
# Finding a strict replacement across a fundamental cut

Remove the tree edge, traverse from one endpoint and inspect every
input edge. Only a crossing of strictly greater weight is eligible.
-/
@[expose] public section
namespace AlgorithmAnalysis.Spanning
open Measured Finset Search Condensation
variable {n m : ℕ}

inductive Work | compare | read | insert | pop | inspect

def pairs (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) :=
  let es := (l.filter (· != a)).map (fun i => (G.x i,G.y i))
  es ++ rev es

theorem pairs_mem (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) (x y : Fin n) :
    y ∈ adj (pairs G l a) x ↔
      ∃ e ∈ l.toFinset.erase a, (G.x e = x ∧ G.y e = y) ∨ (G.x e = y ∧ G.y e = x) := by
  simp [adj_iff,pairs,rev,Function.comp_def]
  grind

theorem pairs_length (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) :
    (pairs G l a).length ≤ 2*l.length := by
  simp only [pairs,rev,List.length_append,List.length_map,two_mul]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

def paint (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) : Measured Work (Color n) :=
  ((make (pairs G l a)).reprice Work 1).bind fun g =>
    ((Bounds.traverse ⟨g,fun _ => []⟩ [G.x a]).reprice Work 1).map fun d v =>
      d[v]'v.isLt |>.isSome

variable {G : EdgeArray n m} {l : List (Fin m)} {a e : Fin m} {c : Color n}

theorem paint_path (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) (v : Fin n) :
    (paint G l a).value v ↔ Path (adj (pairs G l a)) (G.x a) v :=
  reach_iff _ _ _

theorem paint_spec (t : Tree G l.toFinset) (ha : a ∈ l) :
    (paint G l a).Ensures (4*l.length+1) (Cut G l.toFinset a) := by
  constructor
  · have bound := Bounds.stack_bound (adj (pairs G l a)) [G.x a]
    have eq : Bucket.arcs ⟨adj (pairs G l a),fun _ => []⟩ = (pairs G l a).length :=
      (make_spec _).2
    simp only [eq,List.length_singleton] at bound
    have size := pairs_length G l a
    simp only [paint,Measured.reprice,Measured.bind,Measured.map,one_mul,(make_spec _).1]
    unfold adj at bound
    omega
  · constructor
    · intro e he
      apply Bool.eq_iff_iff.mpr
      rw [paint_path,paint_path]
      exact ⟨fun r => r.step ((pairs_mem _ _ _ _ _).mpr ⟨e,he,.inl ⟨rfl,rfl⟩⟩),
        fun r => r.step ((pairs_mem _ _ _ _ _).mpr ⟨e,he,.inr ⟨rfl,rfl⟩⟩)⟩
    · obtain ⟨d,cut⟩ := t.cut (List.mem_toFinset.mpr ha)
      intro eq
      have hy := (paint_path G l a (G.y a)).mp
        (eq.symm.trans ((paint_path G l a (G.x a)).mpr .root))
      have const (v : Fin n) (p : Path (adj (pairs G l a)) (G.x a) v) : d (G.x a) = d v := by
        induction p with
        | root => rfl
        | step _ edge ih =>
          obtain ⟨i,hi,eq⟩ := (pairs_mem _ _ _ _ _).mp edge
          rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ih.trans (cut.quiet _ hi)
          · exact ih.trans (cut.quiet _ hi).symm
      exact cut.apart (const _ hy)

def eligible (G : EdgeArray n m) (c : Color n) (a e : Fin m) :=
  decide (G.w a < G.w e) && (c (G.x e) != c (G.y e))

theorem eligible_iff (t : Tree G l.toFinset) (ha : a ∈ l) (h : Cut G l.toFinset a c) :
    eligible G c a e ↔ Offer G l.toFinset a e := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
  refine ⟨fun p => ⟨List.mem_toFinset.mpr ha,p.1,c,h,p.2⟩,?_⟩
  rintro ⟨_,gt,d,hd,diff⟩
  exact ⟨gt,fun eq => diff ((h.same hd t _ _).mp eq)⟩

def replacement (G : EdgeArray n m) (l : List (Fin m)) (a : Fin m) :=
  (paint G l a).bind fun c =>
    ((ArcSelect.scan (eligible G c a) G.w (List.finRange m)).reprice Work 1).map
      (Option.map (a,·))

def Best (G : EdgeArray n m) (T : Edges m) (a : Fin m) : Option (Fin m × Fin m) → Prop
  | none => ∀ e, ¬ Offer G T a e
  | some (b,e) => b = a ∧ Offer G T b e ∧ ∀ i, Offer G T a i → G.w e ≤ G.w i

theorem replacement_spec (t : Tree G l.toFinset) (ha : a ∈ l) :
    (replacement G l a).Ensures (4*l.length+1+m) (Best G l.toFinset a) := by
  apply (paint_spec t ha).bind
  intro c h
  obtain ⟨cost,choice⟩ := ArcSelect.scan_spec (eligible G c a) G.w (List.finRange m)
  constructor
  · simp [Measured.reprice,Measured.map,cost]
  · simp only [Measured.reprice,Measured.map]
    cases r : (ArcSelect.scan (eligible G c a) G.w (List.finRange m)).value with
    | none =>
      rw [r] at choice
      exact fun i ok => choice _ (List.mem_finRange _) ((eligible_iff t ha h).mpr ok)
    | some e =>
      rw [r] at choice
      exact ⟨rfl,(eligible_iff t ha h).mp choice.2.1,
          fun i ok => choice.2.2 _ (List.mem_finRange _) ((eligible_iff t ha h).mpr ok)⟩

end AlgorithmAnalysis.Spanning
