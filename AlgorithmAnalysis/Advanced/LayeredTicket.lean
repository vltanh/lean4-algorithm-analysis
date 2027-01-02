module
public import AlgorithmAnalysis.Advanced.SparseTicket

/-!
# A state graph for a single discount

A vertex records the location and whether the ticket has been spent.
Only a discounted edge changes the flag. Starting unspent and finishing
spent forces exactly one such edge, even on a closed walk.
-/
@[expose] public section
namespace AlgorithmAnalysis.SparseTicket
open Measured WalkQueue
variable {n : ℕ}

abbrev Node (n : ℕ) := Fin n ×ₗ Bool
def node (x : Fin n) (flag : Bool) : Node n := toLex (x,flag)

def same (flag : Bool) (e : Arc (Fin n)) : Arc (Node n) :=
  (node e.1 flag,node e.2.1 flag,e.2.2)

def spend (e : Arc (Fin n)) : Arc (Node n) :=
  (node e.1 false,node e.2.1 true,e.2.2/2)

def layers (es : Edges n) := es.map (same false) ++ es.map (same true) ++ es.map spend

theorem embed {es : Edges n} {s v : Fin n} {d : ℕ} (p : Walk (rows es) s v d)
    (flag : Bool) : Walk (rows (layers es)) (node s flag) (node v flag) d := by
  induction p with
  | start => exact .start
  | @step x y b w _ h ih =>
    have m := (rows_iff _ _ _ _).mp h
    refine .step ih ((rows_iff _ _ _ _).mpr (List.mem_append_left _ ?_))
    cases flag
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

def Status (es : Edges n) (s : Fin n) (u : Node n) (d : ℕ) :=
  if (ofLex u).2 then Ticketed es s (ofLex u).1 d else Walk (rows es) s (ofLex u).1 d

theorem decode {es : Edges n} {s : Fin n} {v : Node n} {d : ℕ}
    (p : Walk (rows (layers es)) (node s false) v d) : Status es s v d := by
  induction p with
  | start => exact Walk.start
  | @step x y b w _ h ih =>
    rw [rows_iff,layers] at h
    simp only [List.mem_append,List.mem_map] at h
    rcases h with (⟨⟨u,v,c⟩,m,h⟩|⟨⟨u,v,c⟩,m,h⟩)|⟨⟨u,v,c⟩,m,h⟩
    · simp only [same,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact Walk.step ih ((rows_iff _ _ _ _).mpr m)
    · simp only [same,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      change Ticketed es s u b at ih
      obtain ⟨l,r,z,i,j,e,a,t,rfl⟩ := ih
      exact ⟨l,r,z,i,j+c,e,a,t.step ((rows_iff _ _ _ _).mpr m),Nat.add_assoc _ _ _ |>.symm⟩
    · simp only [spend,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨u,v,c,b,0,m,ih,.start,rfl⟩

theorem layer_iff (es : Edges n) (s t : Fin n) (d : ℕ) :
    Walk (rows (layers es)) (node s false) (node t true) d ↔ Ticketed es s t d := by
  refine ⟨fun h => decode h,?_⟩
  rintro ⟨u,v,w,i,j,m,a,b,rfl⟩
  have e : (node v true,w/2) ∈ rows (layers es) (node u false) :=
    (rows_iff _ _ _ _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  exact ((embed a false).step e).append (embed b true)

def layered (es : Edges n) (s t : Fin n) :=
  (dijkstra (layers es) (node s false)).map fun f => fare (f (node t true))

theorem layered_spec (es : Edges n) (s t : Fin n) :
    (layered es s t).Ensures (bound 1 (3*es.length)) fun q =>
      ∀ z, Closure.le q z ↔ Closure.le (offers es s t).value z := by
  have e : (layers es).length = 3*es.length := by simp [layers]; omega
  refine ⟨by rw [← e]; exact (dijkstra_spec _ _).1,fun z => ?_⟩
  simp only [layered,Measured.map,fare_spec,layer_iff,(offers_spec es s t z).2]

theorem agreement (es : Edges n) (s t : Fin n) :
    (layered es s t).value = (offers es s t).value := by
  have q := (layered_spec es s t).2
  cases a : (layered es s t).value <;> cases b : (offers es s t).value <;>
    rw [a,b] at q <;> simp [Closure.le] at q ⊢
  · rename_i z; exact lt_irrefl z (q z)
  · rename_i z; exact lt_irrefl z (q z)
  · exact le_antisymm ((q _).mpr le_rfl) ((q _).mp le_rfl)
  · rename_i z; have := q (z-1); omega
  · rename_i z; have := q (z-1); omega

end AlgorithmAnalysis.SparseTicket
