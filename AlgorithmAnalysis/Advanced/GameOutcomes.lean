module
public import AlgorithmAnalysis.Advanced.GameTable
public import AlgorithmAnalysis.Graphs.Traversal.Retrograde

/-!
# Acyclic games and retrograde analysis

On well-founded moves the draw region is empty. The vertices lost by
the player to move are exactly the zeroes of a Grundy labeling.
-/

@[expose] public section
namespace AlgorithmAnalysis.Retrograde
variable {n : ℕ} {es : Edges n}

theorem no_draw (wf : WellFounded (fun x y => (y,x) ∈ es)) (x : V n) :
    (solve es).value[x].outcome ≠ .draw := by
  induction x using wf.induction with
  | h x ih =>
    intro d
    obtain ⟨y,m,dy⟩ := ((solved es).draw d).1
    exact ih y m dy

theorem acyclic_cost (wf : WellFounded (fun x y => (y,x) ∈ es)) :
    (solve es).cost = n+3*es.length := by
  have z : reserve es (solve es).value = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e _
    exact fun b => no_draw wf e.2 (beq_iff_eq.mp b)
  simpa [z] using (solve_spec es).2

theorem grundy (wf : WellFounded (fun x y => (y,x) ∈ es)) {g : V n → ℕ}
    (labels : Grundy.Values (fun x y => (x,y) ∈ es) g) (x : V n) :
    (solve es).value[x].outcome = .loss ↔ g x = 0 := by
  let lost (x : V n) := (solve es).value[x].outcome = .loss
  apply Grundy.outcome labels wf lost _ x
  intro p
  constructor
  · intro l q m
    have eq := ((solved es).loss l m).1
    unfold lost
    rw [eq]; decide
  · intro h
    have ne := no_draw wf p
    unfold lost
    cases e : (solve es).value[p].outcome with
    | win =>
      obtain ⟨q,_,m,l,_⟩ := (solved es).win e
      exact False.elim (h q m l)
    | loss => rfl
    | draw => contradiction

open Topological GameTable

def edgesOf (g : Topological.Incoming) (n : ℕ) : Edges n :=
  (List.finRange n).flatMap (fun x =>
    (g x.val).map (fun y => (x,⟨y.val,y.isLt.trans x.isLt⟩)))

theorem edgesOf_iff (g : Topological.Incoming) (x y : V n) :
    (x,y) ∈ edgesOf g n ↔ y.val ∈ moves g x.val := by
  simp [edgesOf,moves,List.mem_flatMap,Fin.ext_iff]
  constructor
  · rintro ⟨i,j,m,e,r⟩
    obtain rfl := Fin.ext e
    exact ⟨j,m,r⟩
  · rintro ⟨j,m,r⟩
    exact ⟨x,j,m,rfl,r⟩

theorem earlier (g : Topological.Incoming) (n : ℕ) :
    WellFounded (fun x y => (y,x) ∈ edgesOf g n) :=
  Subrelation.wf (fun {x y} m => GameTable.earlier g ((edgesOf_iff g y x).mp m))
    (measure Fin.val).wf

theorem table_agrees (g : Topological.Incoming) (x : V n) :
    (solve (edgesOf g n)).value[x].outcome = .loss ↔ (table g n).value[x] = 0 := by
  have v : Grundy.Values (fun i j => (i,j) ∈ edgesOf g n) (fun i => label g i.val) := by
    constructor
    · intro i j m
      exact (labels g).avoid _ _ ((edgesOf_iff _ _ _).mp m)
    · intro i k lt
      obtain ⟨y,m,b⟩ := (labels g).reach _ _ lt
      let j : V n := ⟨y,(GameTable.earlier g m).trans i.isLt⟩
      exact ⟨j,(edgesOf_iff _ _ _).mpr m,b⟩
  have e : (table g n).value[x] = label g x.val := (table_spec g n).1 x x.isLt
  rw [e]
  exact grundy (earlier g n) v x

end AlgorithmAnalysis.Retrograde
