module
public import AlgorithmAnalysis.Advanced.SparseDijkstra
public import AlgorithmAnalysis.Advanced.ShortestWalks

/-!
# Route multiplicities and edge counts

At a positive cost, every route chooses a final edge occurrence and a
route to its tail with the remaining cost. Recording the number of
edges once per choice distinguishes equal-cost parallel alternatives.
-/
@[expose] public section
namespace AlgorithmAnalysis.RouteCounts
open WalkQueue
variable {V : Type} [LinearOrder V] {es : List (Arc V)} {s v : V} {d : ℕ}

def base (s v : V) (d : ℕ) := if s=v ∧ d=0 then [0] else ([] : List ℕ)

/-- Edge counts of all routes of total cost d on a positive-weight graph. -/
def lengths (es : List (Arc V)) (s v : V) (d : ℕ) : List ℕ :=
  base s v d ++ (rows (rev es) v).flatMap fun e =>
    if 0 < e.2 ∧ e.2 ≤ d then (lengths es s e.1 (d-e.2)).map Nat.succ else []
termination_by d
decreasing_by omega

theorem lengths_walk {m : ℕ} (h : m ∈ lengths es s v d) : Walk (rows es) s v d := by
  induction d using Nat.strong_induction_on generalizing v m with
  | ind d ih =>
    rw [lengths] at h
    rcases List.mem_append.mp h with a|b
    · rw [base] at a
      split at a
      next q => obtain ⟨rfl,rfl⟩ := q; exact .start
      · contradiction
    · obtain ⟨⟨u,w⟩,e,c⟩ := List.mem_flatMap.mp b
      split at c
      next q =>
        obtain ⟨r,j,_⟩ := List.mem_map.mp c
        dsimp at q j
        have p := ih (d-w) (by omega) j
        simpa [Nat.sub_add_cancel q.2] using p.step ((rev_iff _ _ _ _).mp e)
      · contradiction

theorem walk_lengths (h : Walk (rows es) s v d) (pos : Positive (rows es)) :
    ∃ m, m ∈ lengths es s v d := by
  induction h with
  | start =>
    rw [lengths]
    exact ⟨0,List.mem_append_left _ (by simp [base])⟩
  | @step u v b w _ e ih =>
    obtain ⟨m,l⟩ := ih
    rw [lengths]
    refine ⟨m+1,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(u,w),(rev_iff _ _ _ _).mpr e,?_⟩)⟩
    simp [pos _ _ _ e,l]

structure Profile where
  count : ℕ
  least : Option ℕ
  most : Option ℕ
  deriving Repr, BEq

def stats (xs : List ℕ) : Profile := ⟨xs.length,xs.min?,xs.max?⟩

def combine (a b : Profile) : Profile :=
  ⟨a.count+b.count,Option.merge min a.least b.least,Option.merge max a.most b.most⟩

def extend (a : Profile) : Profile :=
  ⟨a.count,a.least.map Nat.succ,a.most.map Nat.succ⟩

theorem combine_spec (xs ys : List ℕ) : combine (stats xs) (stats ys) = stats (xs ++ ys) := by
  have m : Option.merge min xs.min? ys.min? = (xs ++ ys).min? := by
    induction xs with
    | nil => simp [Option.merge]; cases ys.min? <;> rfl
    | cons x xs ih =>
      rw [List.cons_append,List.min?_cons,List.min?_cons,← ih]
      cases xs.min? <;> cases ys.min? <;> simp [Option.merge,min_assoc]
  have n : Option.merge max xs.max? ys.max? = (xs ++ ys).max? := by
    clear m
    induction xs with
    | nil => simp [Option.merge]; cases ys.max? <;> rfl
    | cons x xs ih =>
      rw [List.cons_append,List.max?_cons,List.max?_cons,← ih]
      cases xs.max? <;> cases ys.max? <;> simp [Option.merge,max_assoc]
  simp [combine,stats,m,n]

theorem extend_spec (xs : List ℕ) : extend (stats xs) = stats (xs.map Nat.succ) := by
  have m : xs.min?.map Nat.succ = (xs.map Nat.succ).min? := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.min?_cons,List.min?_cons,← ih]
      cases xs.min? <;> simp
  have n : xs.max?.map Nat.succ = (xs.map Nat.succ).max? := by
    clear m
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.max?_cons,List.max?_cons,← ih]
      cases xs.max? <;> simp
  simp [extend,stats,m,n]

end AlgorithmAnalysis.RouteCounts
