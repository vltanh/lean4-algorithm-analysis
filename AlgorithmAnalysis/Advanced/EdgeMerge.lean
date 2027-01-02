module
public import AlgorithmAnalysis.Advanced.ConvexChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Advancing a pair of supporting points

The determinant compares the next edge directions without division.
Advance one endpoint and report the pair. The scan keeps both steps
when the directions tie, so collinear points need no special handling.
-/

@[expose] public section
namespace AlgorithmAnalysis.ConvexChains
open Taxicab Measured
variable {a b u v x y d : Point} {xs ys : List Point} {α β : ℝ}

abbrev Pair := Point × Point
inductive Advance | edge

def emit (a b : Point) (tail : Measured Advance (List Pair)) : Measured Advance (List Pair) :=
  ⟨(a,b)::tail.value, 1+tail.cost⟩

/-- Successive pairs after the initial position `(a,b)`. -/
def walk : Point → List Point → Point → List Point → Measured Advance (List Pair)
  | _, [], _, [] => .pure []
  | _, u::us, b, [] => emit u b (walk u us b [])
  | a, [], _, v::vs => emit a v (walk a [] v vs)
  | a, u::us, b, v::vs =>
    if 0 ≤ det (u-a) (v-b) then emit u b (walk u us b (v::vs))
    else emit a v (walk a (u::us) v vs)
termination_by _ xs _ ys => xs.length + ys.length
decreasing_by all_goals simp

def pairs (a : Point) (xs : List Point) (b : Point) (ys : List Point) :=
  (a,b) :: (walk a xs b ys).value

def combine (p : Pair) := p.1+p.2

def sumPath (a b : Path) :=
  (walk a.first a.rest b.first b.rest).map fun l =>
    (⟨a.first+b.first, l.map combine⟩ : Path)

theorem walk_cost (a : Point) (xs : List Point) (b : Point) (ys : List Point) :
    (walk a xs b ys).cost = xs.length + ys.length ∧
    (walk a xs b ys).value.length = xs.length + ys.length := by
  induction a,xs,b,ys using walk.induct with
  | case1 => simp [walk,Measured.pure]
  | case2 _ _ _ _ ih | case3 _ _ _ _ ih =>
    simp only [walk, emit, ih.1, ih.2,List.length_cons,List.length_nil]
    constructor <;> first | trivial | omega
  | case4 _ _ _ _ _ _ h ih | case5 _ _ _ _ _ _ h ih =>
    simp only [walk,h,ite_true,ite_false,emit,ih.1,ih.2,List.length_cons]
    constructor <;> omega

theorem pair_mem {z : Pair} (h : z ∈ pairs a xs b ys) :
    z.1 ∈ a::xs ∧ z.2 ∈ b::ys := by
  induction a,xs,b,ys using walk.induct with
  | case1 => simp [pairs,walk,Measured.pure] at h; simp [h]
  | case2 _ _ _ _ ih =>
    rw [pairs,walk,emit] at h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
  | case3 _ _ _ _ ih =>
    rw [pairs,walk,emit] at h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact ⟨(ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
  | case4 _ _ _ _ _ _ eq ih =>
    rw [pairs,walk,ite_eq_left eq,emit] at h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
  | case5 _ _ _ _ _ _ eq ih =>
    rw [pairs,walk,ite_eq_right eq,emit] at h
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · exact ⟨(ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem walk_last (a : Point) (xs : List Point) (b : Point) (ys : List Point) :
    ((walk a xs b ys).value.map combine).getLastD (a+b) = xs.getLastD a + ys.getLastD b := by
  induction a,xs,b,ys using walk.induct with
  | case1 => simp [walk,Measured.pure]
  | case2 _ _ _ _ ih | case3 _ _ _ _ ih =>
    simp only [walk,emit,List.map_cons,List.getLastD_cons,combine]
    exact ih
  | case4 _ _ _ _ _ _ eq ih | case5 _ _ _ _ _ _ eq ih =>
    simp only [walk,eq,ite_true,ite_false,emit,List.map_cons,List.getLastD_cons,combine]
    simpa only [List.getLastD_cons] using ih

theorem first_turn (l : Turns d a xs) (r : Turns d b ys) :
    Turns d (a+b) ((walk a xs b ys).value.map combine) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [walk,Measured.pure,Turns]
    | cons v vs =>
      simp only [walk,emit,List.map_cons,Turns,combine,add_sub_add_left_eq_sub]
      exact r
  | cons u us =>
    cases ys with
    | nil =>
      simp only [walk,emit,List.map_cons,Turns,combine,add_sub_add_right_eq_sub]
      exact l
    | cons v vs =>
      rw [walk]
      split
      · simp only [emit,List.map_cons,Turns,combine,add_sub_add_right_eq_sub]
        exact l
      · simp only [emit,List.map_cons,Turns,combine,add_sub_add_left_eq_sub]
        exact r

theorem backwards (h : ¬ 0 ≤ det d e) : 0 ≤ det e d := by
  unfold det at *
  linarith

theorem walk_chain (l : Chain a xs) (r : Chain b ys) :
    Chain (a+b) ((walk a xs b ys).value.map combine) := by
  induction a,xs,b,ys using walk.induct with
  | case1 => simp [walk,Measured.pure,Chain]
  | case2 _ _ _ _ ih =>
    simp only [walk,emit,List.map_cons,Chain,combine,add_sub_add_right_eq_sub]
    exact ⟨l.step,first_turn l.turn (show Turns _ _ [] from trivial),ih l.tail r⟩
  | case3 _ _ _ _ ih =>
    simp only [walk,emit,List.map_cons,Chain,combine,add_sub_add_left_eq_sub]
    exact ⟨r.step,first_turn (show Turns _ _ [] from trivial) r.turn,ih l r.tail⟩
  | case4 _ _ _ _ _ _ eq ih =>
    simp only [walk,ite_eq_left eq,emit,List.map_cons,Chain,combine,add_sub_add_right_eq_sub]
    exact ⟨l.step,first_turn l.turn eq,ih l.tail r⟩
  | case5 _ _ _ _ _ _ eq ih =>
    simp only [walk,ite_eq_right eq,emit,List.map_cons,Chain,combine,add_sub_add_left_eq_sub]
    exact ⟨r.step,first_turn (backwards eq) r.turn,ih l r.tail⟩

/-- If advancing the first endpoint lowers its score, no remaining
move of the other endpoint can improve the present pair. -/
theorem stay (down : β ≤ 0) (l : Chain a (u::xs)) (r : Chain b (v::ys))
    (turn : 0 ≤ det (u-a) (v-b)) (lo : score α β u ≤ score α β a) (m : y ∈ b::v::ys) :
    score α β y ≤ score α β b := by
  have next := descent down l.step r.step turn (show score α β (u-a) ≤ 0 by simpa)
  exact downhill down r (by simpa using next) m

theorem walk_support (down : β ≤ 0) (l : Chain a xs) (r : Chain b ys)
    (mx : x ∈ a::xs) (my : y ∈ b::ys) (α : ℝ) :
    ∃ z ∈ pairs a xs b ys, score α β (x+y) ≤ score α β (combine z) := by
  induction a,xs,b,ys using walk.induct generalizing x y with
  | case1 a b =>
    simp at mx my
    exact ⟨_,List.mem_cons_self, by simp [mx,my,combine]⟩
  | case2 a u us b ih =>
    rw [pairs,walk,emit]
    rcases List.mem_cons.mp mx with e|m
    · simp at my
      exact ⟨_,List.mem_cons_self, by simp [e,my,combine]⟩
    · obtain ⟨z,hz,ok⟩ := ih l.tail r m my
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩
  | case3 a b v vs ih =>
    rw [pairs,walk,emit]
    rcases List.mem_cons.mp my with e|m
    · simp at mx
      exact ⟨_,List.mem_cons_self, by simp [e,mx,combine]⟩
    · obtain ⟨z,hz,ok⟩ := ih l r.tail mx m
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩
  | case4 a u us b v vs eq ih =>
    rw [pairs,walk,ite_eq_left eq,emit]
    rcases List.mem_cons.mp mx with e|m
    · subst x
      rcases le_total (score α β a) (score α β u) with improve|stop
      · obtain ⟨z,hz,ok⟩ := ih l.tail r List.mem_cons_self my
        exact ⟨z,List.mem_cons_of_mem _ hz, le_trans (by simpa using improve) ok⟩
      · exact ⟨_,List.mem_cons_self,by simpa [combine] using stay down l r eq stop my⟩
    · obtain ⟨z,hz,ok⟩ := ih l.tail r m my
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩
  | case5 a u us b v vs eq ih =>
    rw [pairs,walk,ite_eq_right eq,emit]
    rcases List.mem_cons.mp my with e|m
    · subst y
      rcases le_total (score α β b) (score α β v) with improve|stop
      · obtain ⟨z,hz,ok⟩ := ih l r.tail mx List.mem_cons_self
        exact ⟨z,List.mem_cons_of_mem _ hz,le_trans (by simpa using improve) ok⟩
      · exact ⟨_,List.mem_cons_self,by simpa [combine] using stay down r l (backwards eq) stop mx⟩
    · obtain ⟨z,hz,ok⟩ := ih l r.tail mx m
      exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

variable {p q : Path}

theorem path_cost (p q : Path) :
    (sumPath p q).cost = p.rest.length+q.rest.length ∧
    (sumPath p q).value.rest.length = p.rest.length+q.rest.length := by
  simp only [sumPath, Measured.map, List.length_map]
  exact walk_cost _ _ _ _

theorem path_last (p q : Path) : (sumPath p q).value.last = p.last+q.last :=
  walk_last _ _ _ _

theorem path_chain (l : Chain p.first p.rest) (r : Chain q.first q.rest) :
    Chain (sumPath p q).value.first (sumPath p q).value.rest := walk_chain l r

theorem path_nodes (p q : Path) :
    (sumPath p q).value.nodes = (pairs p.first p.rest q.first q.rest).map combine := rfl

theorem path_mem (m : x ∈ (sumPath p q).value.nodes) :
    ∃ a ∈ p.nodes, ∃ b ∈ q.nodes, a+b = x := by
  rw [path_nodes] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact ⟨z.1,(pair_mem mz).1,z.2,(pair_mem mz).2,rfl⟩

theorem path_support (down : β ≤ 0) (l : Chain p.first p.rest) (r : Chain q.first q.rest)
    (mx : x ∈ p.nodes) (my : y ∈ q.nodes) (α : ℝ) :
    ∃ z ∈ (sumPath p q).value.nodes, score α β (x+y) ≤ score α β z := by
  obtain ⟨z,mz,le⟩ := walk_support down l r mx my α
  rw [path_nodes]
  exact ⟨_,List.mem_map_of_mem mz,le⟩

end AlgorithmAnalysis.ConvexChains
