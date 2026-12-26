module
public import AlgorithmAnalysis.Graphs.PriorityScan.Offers
public import AlgorithmAnalysis.Graphs.Forests.Prim.Optimal

/-! The weight rule of the generic scan certifies a maximum spanning forest. -/

@[expose] public section

namespace AlgorithmAnalysis.Engine
open Finset AlgorithmAnalysis.RAM
variable {X : Finset ℕ} {a b : ℕ} {r : Keys} {p : Parents}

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

end AlgorithmAnalysis.Engine
