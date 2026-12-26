module
public import AlgorithmAnalysis.Graphs.Engine.Program
public import AlgorithmAnalysis.Graphs.Prim.Optimal

@[expose] public section

/-! Two instances in which the offer is independent of the destination key.
A whole list can be specified without reference to its traversal order. -/
namespace Engine
open Finset Function Nagamochi1992
variable {G : Network} {X : Finset ℕ} {x a b : ℕ} {r s : Keys} {p q : Parents}

structure Offers (G : Network) (x : ℕ) (X : Finset ℕ) (f : ℝ → ℝ)
    (r : Keys) (p : Parents) (s : Keys) (q : Parents) (l : List ℕ) : Prop where
  mono : ∀ y, r y ≤ s y
  change : ∀ y, (s y = r y ∧ q y = p y) ∨
    (y ∈ X ∧ q y = x ∧ ∃ i ∈ l, G.dst i = y ∧ s y = f (G.wt i))
  cover : ∀ i ∈ l, G.dst i ∈ X → f (G.wt i) ≤ s (G.dst i)

theorem offers {d : Rule} {l : List ℕ} (h : Batch d G x X l r p s q)
    (nx : x ∉ X) (F : ℝ → ℝ → ℝ) (e : ∀ u v w, d.eval u v w = F u w) :
    Offers G x X (F (r x)) r p s q l := by
  induction h with
  | nil => exact ⟨fun _ => le_rfl,fun _ => .inl ⟨rfl,rfl⟩,by simp⟩
  | @cons i l r p u v t z C _ ih =>
    rw [e] at C
    have ux : u x = r x := by
      rcases C.form with ⟨h,_⟩ | ⟨hy,_,h,_⟩
      · rw [h]
      rw [h,update_of_ne (ne_of_mem_of_not_mem hy nx).symm]
    rw [ux] at ih
    refine ⟨fun y => le_trans ?_ (ih.mono y),?_,?_⟩
    · rcases C.form with ⟨h,_⟩ | ⟨_,le,h,_⟩
      · rw [h]
      rw [h]
      by_cases hy : y = G.dst i
      · subst y; rw [update_self]; exact le.le
      rw [update_of_ne hy]
    · intro y
      rcases ih.change y with ⟨h,k⟩|⟨hy,par,j,hj,eq,w⟩
      · rw [h,k]
        rcases C.form with ⟨m,n⟩|⟨mem,_,m,n⟩
        · exact .inl ⟨by rw [m],by rw [n]⟩
        rw [m,n]
        by_cases hy : y = G.dst i
        · subst y; exact .inr ⟨mem,update_self ..,i,List.mem_cons_self,rfl,update_self ..⟩
        exact .inl ⟨update_of_ne hy ..,update_of_ne hy ..⟩
      exact .inr ⟨hy,par,j,List.mem_cons_of_mem _ hj,eq,w⟩
    · intro j hj h
      rcases List.mem_cons.mp hj with rfl|hl
      · exact (C.covers h).trans (ih.mono _)
      exact ih.cover j hl h

def ofPrim (G : Prim.Network) : Network :=
  ⟨G.n,G.adj,G.dst,G.wt,fun _ => G.low,fun x hx i hi => (G.valid x hx i hi).1⟩

theorem trace_prim {G : Prim.Network} (h : Trace .weight (ofPrim G) X r p a b) :
    Prim.Ready G X r p := by
  induction h with
  | start init => exact Prim.start init
  | @step X r p a b x s q _ hx best u ih =>
    have H := offers u (notMem_erase _ _) (fun _ w => w) (by intros; rfl)
    refine ih.step hx best ⟨H.mono,?_,?_⟩
    · intro y
      rcases H.change y with e|⟨hy,hq,i,hi,eq,w⟩
      · exact .inl e
      exact .inr ⟨hy,hq,ih.sub x hx,i,hi,eq,w.symm⟩
    · rintro y w hy ⟨_,i,hi,rfl,rfl⟩
      exact H.cover _ hi hy

theorem generic_prim {G : Prim.Network} {m : Memory} (I : Input (ofPrim G) m) :
    Within (greedy .weight) m (time G.n G.m) fun t =>
      Prim.Certificate G (t.realArray "r") (t.natArray "par") :=
  (greedy_spec .weight I).mono le_rfl (fun _ h => (trace_prim h).finish)

end Engine
