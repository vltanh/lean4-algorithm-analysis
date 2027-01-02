module
public import AlgorithmAnalysis.Graphs.Traversal.Condensation

/-!
# Maximum reward on a condensation DAG

Each representative stores its component's reward plus the largest
continuation along a crossing arc. An entry inside the same component
offers no continuation, and repeated arcs leave the maximum unchanged.
-/
@[expose] public section
namespace AlgorithmAnalysis.Condensation
open Measured Finset Bucket
variable {n : ℕ} {es : Edges n} {q : Partition n}

def peak (w : Weights n) : List (V n) → Measured Event ℕ
  | [] => .pure 0
  | v::vs => (peak w vs).bind fun b => tick Event (max (w v) b)

theorem peak_spec (w : Weights n) (vs : List (V n)) :
    let b := peak w vs
    b.cost = vs.length ∧ (∀ v ∈ vs, w v ≤ b.value) ∧
      (b.value=0 ∨ ∃ v ∈ vs, b.value=w v) := by
  induction vs with
  | nil => exact ⟨rfl,by simp,.inl rfl⟩
  | cons v vs ih =>
    obtain ⟨c,h,d⟩ := ih
    simp only [peak,Measured.bind,tick,c,List.length_cons]
    refine ⟨trivial,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|e
      · exact le_max_left _ _
      · exact (h _ e).trans (le_max_right _ _)
    rcases le_total (peak w vs).value (w v) with l|r
    · exact .inr ⟨_,List.mem_cons_self,max_eq_left l⟩
    rw [max_eq_right r]
    exact d.imp_right (fun ⟨x,e,t⟩ => ⟨_,List.mem_cons_of_mem _ e,t⟩)

def continuation (d : Weights n) (v x : V n) := if x=v then 0 else d x

def scores (g : Row n) (w : Weights n) : List (V n) → Measured Event (Weights n)
  | [] => .pure (fun _ => 0)
  | v::vs => (scores g w vs).bind fun d =>
    (peak (continuation d v) (g v)).bind fun m =>
      tick Event (Function.update d v (w v+m))

def Recurrence (g : Row n) (w d : Weights n) (v : V n) :=
  w v ≤ d v ∧ (∀ x ∈ g v, x ≠ v → w v + d x ≤ d v) ∧
  (d v = w v ∨ ∃ x ∈ g v, x ≠ v ∧ d v = w v + d x)

def Closed (g : Row n) (xs : List (V n)) := ∀ x ∈ xs, ∀ y ∈ g x, y ≠ x → y ∈ xs

theorem score_spec (g : Row n) (w : Weights n) (idx : V n → ℕ)
    (up : ∀ x y, y ∈ g x → y ≠ x → idx x < idx y)
    (vs : List (V n)) (closed : Closed g vs)
    (order : vs.Pairwise (fun x y => idx x < idx y)) :
    let z := scores g w vs
    z.cost = vs.length + (vs.map (fun x => (g x).length)).sum ∧
    ∀ x ∈ vs, Recurrence g w z.value x := by
  induction vs with
  | nil => exact ⟨rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨early,ord⟩ := List.pairwise_cons.mp order
    have ne {x} (m : x ∈ vs) : x ≠ v := by
      intro e
      exact (ne_of_lt (early x m)) (congrArg idx e.symm)
    have tail : Closed g vs := by
      intro x m y e l
      have u := (early x m).trans (up _ _ e l)
      exact (List.mem_cons.mp (closed _ (List.mem_cons_of_mem _ m) _ e l)).resolve_left
        (fun p => (ne_of_lt u) (congrArg idx p.symm))
    obtain ⟨c,h⟩ := ih tail ord
    let d := (scores g w vs).value
    obtain ⟨a,b,e⟩ := peak_spec (continuation d v) (g v)
    rw [scores]
    simp only [Measured.bind,tick,List.length_cons,List.map_cons,List.sum_cons,c]
    refine ⟨by unfold d at a; omega,fun x m => ?_⟩
    rcases List.mem_cons.mp m with rfl|l
    · unfold Recurrence
      rw [Function.update_self]
      refine ⟨Nat.le_add_right _ _,?_,?_⟩
      · intro y m ny
        rw [Function.update_of_ne ny]
        apply Nat.add_le_add_left
        simpa [continuation,ny] using b _ m
      rcases e with zero|⟨y,m,eq⟩
      · exact .inl (congrArg (w x + ·) zero)
      by_cases ny : y=x
      · simp [continuation,ny] at eq
        exact .inl (congrArg (w x + ·) eq)
      · refine .inr ⟨y,m,ny,?_⟩
        rw [Function.update_of_ne ny]
        exact congrArg (w x + ·) (by simpa [continuation,ny,d] using eq)
    · obtain ⟨u,r,t⟩ := h x l
      unfold Recurrence
      rw [Function.update_of_ne (ne l)]
      refine ⟨u,fun y m ny => ?_,t.imp_right ?_⟩
      · rw [Function.update_of_ne (ne (tail _ l _ m ny))]
        exact r _ m ny
      · rintro ⟨y,m,ny,e⟩
        exact ⟨y,m,ny,by rwa [Function.update_of_ne (ne (tail _ l _ m ny))]⟩

def prepare (q : Partition n) (es : Edges n) (w : Weights n) :=
  (make (project q es)).bind fun g => (gather q w (List.finRange n)).bind fun a =>
    scores g a q.order

def prize (q : Partition n) (w : Weights n) (v : V n) := ∑ x ∈ cell q v, w x

theorem Correct.prepare_spec (h : Correct es q) (w : Weights n) :
    let z := prepare q es w
    z.cost = 2*n+2*es.length ∧
    ∀ x, Recurrence (adj (project q es)) (prize q w) z.value x := by
  have all (x : V n) := h.perm.mem_iff.mpr (List.mem_finRange x)
  have ord : q.order.Pairwise (fun x y => pos q x < pos q y) := by
    have nd := h.perm.nodup_iff.mpr (List.nodup_finRange _)
    refine List.pairwise_iff_getElem.mpr (fun i j hi hj lt => ?_)
    simp only [pos,nd.idxOf_getElem,lt]
  obtain ⟨cost,rec⟩ := score_spec _ (prize q w) _ h.increases _ (fun _ _ y _ _ => all y) ord
  rw [h.perm.length_eq,List.length_finRange,
    (h.perm.map _).sum_eq,(make_spec _).2,project,List.length_map] at cost
  obtain ⟨a,b⟩ := gather_spec q w
  have e : (gather q w (List.finRange n)).value = prize q w := funext b
  rw [prepare]
  simp only [Measured.bind,(make_spec _).1,e,a]
  have s : (project q es).length = es.length := List.length_map _
  refine ⟨?_,fun x => rec _ (all x)⟩
  unfold adj project at *
  rw [List.length_map]
  omega

end AlgorithmAnalysis.Condensation
