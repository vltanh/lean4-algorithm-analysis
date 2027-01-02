module
public import AlgorithmAnalysis.Graphs.Forests.SourcePrice
public import AlgorithmAnalysis.Graphs.Traversal.Cost

/-!
# Restoring a cut after a price reduction

Delete the entrances temporarily. A stack traversal from the root
identifies the tails that remain reachable. Retain one entrance from
such a tail, together with the tight arcs that reconnect its component.
-/
@[expose] public section
namespace AlgorithmAnalysis.Arborescence
open Measured Condensation
variable {n m : ℕ}

def reachable (G : EdgeArray n m) (r : Fin n) (P : Mask m) : Measured Work (Mask n) :=
  ((make (arcs G P)).reprice Work 1).bind fun g =>
    ((Bounds.traverse ⟨g,fun _ => []⟩ [r]).reprice Work 1).map fun d v =>
      d[v]'v.isLt |>.isSome

theorem reachable_spec (G : EdgeArray n m) (r : Fin n) (P : Mask m) :
    (reachable G r P).Ensures (2*m+1) (fun b => ∀ v, b v ↔ Reaches G P r v) := by
  refine ⟨?_,fun v => Search.reach_iff _ _ _⟩
  have bound := Bounds.stack_bound (adj (arcs G P)) [r]
  have eq : Bucket.arcs ⟨adj (arcs G P),fun _ => []⟩ = (arcs G P).length :=
    (make_spec _).2
  simp only [eq,List.length_singleton] at bound
  have size := arcs_length G P
  simp only [reachable,Measured.reprice,Measured.bind,Measured.map,one_mul,(make_spec _).1]
  unfold adj at bound
  omega

def legal (G : EdgeArray n m) (X : Mask n) (P : Mask m) (b : Mask n) (i : Fin m) :=
  P i && enters G X i && b (G.x i)

def repair (G : EdgeArray n m) (r : Fin n) (X : Mask n) (w : Cost m) (P : Mask m) :=
  (reachable G r (avoid P (enters G X))).bind fun b =>
    (first? Work (legal G X P b) (List.finRange m)).bind fun a =>
      materialize Work (patch G X w P a)

theorem repair_spec {G : EdgeArray n m} {r : Fin n} {X : Mask n} {w : Cost m}
    {P : Mask m} {d : ℤ} (src : Source G r w X) (p : Price G X w d)
    (nonneg : Nonnegative w) (opt : Cheapest G r (lower G X w d) P) :
    (repair G r X w P).Ensures (4*m+1) (Cheapest G r w) := by
  rw [show 4*m+1 = 2*m+1+(m+m) by omega]
  apply (reachable_spec G r (avoid P (enters G X))).bind
  intro b seen
  have h := first_spec Work (legal G X P b) (List.finRange m)
  rw [List.length_finRange] at h
  apply h.bind
  intro a ha
  rw [materialize_exact,show cache (patch G X w P a) = patch G X w P a from
    funext (cache_at _)]
  refine ⟨le_rfl,?_⟩
  cases a with
  | none =>
    obtain ⟨i,hi,hit,path⟩ := src.entry opt.1
    exact False.elim (List.find?_eq_none.mp ha.symm i (List.mem_finRange i)
      (by simp [legal,hi,hit,(seen _).mpr path]))
  | some a =>
    have ok := List.find?_some ha.symm
    simp [legal] at ok
    exact src.patch_spec p nonneg opt ok.1.1 ok.1.2 ((seen _).mp ok.2)

end AlgorithmAnalysis.Arborescence
