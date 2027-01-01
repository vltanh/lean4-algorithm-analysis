module
public import AlgorithmAnalysis.DynamicProgramming.Grid
public import Mathlib.Data.List.Nodup

/-!
# Counting and optimizing monotone grid paths

Rows and columns are ordered lists. An absent weight blocks the cell.
A route starts at the first cell and ends at the last, moving down or
right. The table keeps a count and one best route, with persistent tails
shared between cells. An absent optimum means there is no route.
-/

@[expose] public section
namespace AlgorithmAnalysis.GridPaths

inductive Step where | down | right
  deriving DecidableEq, Repr

abbrev Route := List Step × ℤ
def prepend (s : Step) (x : ℤ) (p : Route) : Route := (s :: p.1, x + p.2)

structure Result where
  ways : ℕ
  best : Option Route
  deriving Repr

def zero : Result := ⟨0,none⟩
def start (x : ℤ) : Result := ⟨1,some ([],x)⟩
def extend (s : Step) (x : ℤ) (z : Result) : Result :=
  ⟨z.ways, z.best.map (prepend s x)⟩

def merge (u v : Result) : Result :=
  ⟨u.ways + v.ways, Option.merge (fun a b => if b.2 ≤ a.2 then a else b) u.best v.best⟩

def Best (xs : List Route) : Option Route → Prop
  | none => xs = []
  | some p => p ∈ xs ∧ ∀ q ∈ xs, q.2 ≤ p.2

def Good (xs : List Route) (z : Result) := z.ways = xs.length ∧ Best xs z.best
variable {xs ys : List Route} {u v : Result}

theorem Good.extend (h : Good xs u) (s : Step) (x : ℤ) :
    Good (xs.map (prepend s x)) (GridPaths.extend s x u) := by
  obtain ⟨size,best⟩ := h
  refine ⟨by simp [GridPaths.extend, size], ?_⟩
  simp only [GridPaths.extend]
  cases e : u.best with
  | none =>
    rw [e] at best
    exact by simp [Best, show xs = [] from best]
  | some p =>
    rw [e] at best
    refine ⟨List.mem_map.mpr ⟨p,best.1,rfl⟩, ?_⟩
    intro q hq
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hq
    exact Int.add_le_add_left (best.2 w mem) _

theorem Good.merge (a : Good xs u) (b : Good ys v) :
    Good (xs ++ ys) (GridPaths.merge u v) := by
  obtain ⟨len,left⟩ := a
  obtain ⟨size,right⟩ := b
  refine ⟨by simp [GridPaths.merge, len, size], ?_⟩
  simp only [GridPaths.merge]
  cases e : u.best with
  | none =>
    rw [e] at left
    simpa [show xs = [] from left] using right
  | some p =>
    rw [e] at left
    cases f : v.best with
    | none =>
      rw [f] at right
      simpa [show ys = [] from right] using left
    | some q =>
      rw [f] at right
      simp only [Option.merge]
      split
      next h =>
        refine ⟨List.mem_append_left _ left.1, ?_⟩
        intro w hw
        rcases List.mem_append.mp hw with l | r
        · exact left.2 w l
        · exact Int.le_trans (right.2 w r) h
      next h =>
        refine ⟨List.mem_append_right _ right.1, ?_⟩
        intro w hw
        rcases List.mem_append.mp hw with l | r
        · have := left.2 w l
          omega
        · exact right.2 w r

variable {α β : Type} (weight : α → β → Option ℤ)

/-- Enumeration gives the specification and distinguishes paths with equal rewards. -/
def routes : List α → List β → List Route
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    match weight a b with
    | none => []
    | some x =>
      if as.isEmpty && bs.isEmpty then [([],x)]
      else (routes as (b :: bs)).map (prepend .down x) ++
        (routes (a :: as) bs).map (prepend .right x)
termination_by as bs => as.length + bs.length
decreasing_by all_goals simp

theorem distinct (as : List α) (bs : List β) :
    ((routes weight as bs).map Prod.fst).Nodup := by
  match as, bs with
  | [], _ => simp [routes]
  | _ :: _, [] => simp [routes]
  | a :: as, b :: bs =>
    rw [routes]
    split
    · simp
    split
    · simp
    simp only [List.map_append, List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · simpa [List.map_map, Function.comp_def, prepend] using
        (distinct as (b :: bs)).map (f := (Step.down :: ·)) (by simp [Function.Injective])
    · simpa [List.map_map, Function.comp_def, prepend] using
        (distinct (a :: as) bs).map (f := (Step.right :: ·)) (by simp [Function.Injective])
    · simp [List.mem_map, prepend]
termination_by as.length + bs.length
decreasing_by all_goals simp

def cell (a : α) (b : β) (below next : Option Result) : Result :=
  match weight a b with
  | none => zero
  | some x =>
    if below.isNone && next.isNone then start x
    else merge (extend .down x (below.getD zero)) (extend .right x (next.getD zero))

def rule : Grid.Rule α β (Option Result) where
  right _ := none
  bottom _ := none
  combine a b u v _ := some (cell weight a b u v)

def solve (as : List α) (bs : List β) :=
  (Grid.solve (rule weight) as bs).map (fun z => z.getD zero)

private def Correct (as : List α) (bs : List β) (ans : Option Result) :=
  ans.isNone = (as.isEmpty || bs.isEmpty) ∧ Good (routes weight as bs) (ans.getD zero)

theorem solve_spec (as : List α) (bs : List β) :
    (solve weight as bs).cost = as.length * bs.length ∧
    Good (routes weight as bs) (solve weight as bs).value := by
  have localStep (a : α) (us : List α) (b : β) (vs : List β) (d r e : Option Result)
      (hd : Correct weight us (b :: vs) d) (hr : Correct weight (a :: us) vs r)
      (_ : Correct weight us vs e) :
      Correct weight (a :: us) (b :: vs) ((rule weight).combine a b d r e) := by
    obtain ⟨ed,gd⟩ := hd
    obtain ⟨er,gr⟩ := hr
    simp at ed er
    refine ⟨rfl,?_⟩
    change Good _ (cell weight a b d r)
    rw [routes, cell, ed, er]
    cases weight a b with
    | none => exact ⟨rfl,rfl⟩
    | some x =>
      dsimp only
      split
      · exact ⟨rfl,List.mem_cons_self,by simp⟩
      · exact (gd.extend .down x).merge (gr.extend .right x)
  obtain ⟨c,_,ok⟩ := Grid.solve_spec (rule weight) (Correct weight)
    (fun ys => ⟨rfl, by rw [routes]; exact ⟨rfl,rfl⟩⟩)
    (fun x xs => ⟨rfl, by simp [routes, rule, Good, Best, zero]⟩) localStep as bs
  exact ⟨c,ok⟩

def count (as : List α) (bs : List β) := (solve weight as bs).map Result.ways
def best (as : List α) (bs : List β) := (solve weight as bs).map Result.best

theorem count_spec (as : List α) (bs : List β) :
    (count weight as bs).cost = as.length * bs.length ∧
    (count weight as bs).value = (routes weight as bs).length :=
  ⟨(solve_spec weight as bs).1,(solve_spec weight as bs).2.1⟩

theorem best_spec (as : List α) (bs : List β) :
    (best weight as bs).cost = as.length * bs.length ∧
    Best (routes weight as bs) (best weight as bs).value :=
  ⟨(solve_spec weight as bs).1,(solve_spec weight as bs).2.2⟩

end AlgorithmAnalysis.GridPaths
