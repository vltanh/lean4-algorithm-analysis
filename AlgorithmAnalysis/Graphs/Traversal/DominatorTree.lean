module
public import AlgorithmAnalysis.Graphs.Traversal.Dominance
public import AlgorithmAnalysis.Graphs.Traversal.Lifting

/-!
# The immediate dominator tree

For a reachable nonroot vertex, retain the deepest strict dominator
encountered in a scan. Every other strict dominator dominates the
chosen parent. The source is its own parent and unreachable vertices
have no entry.
-/
@[expose] public section
namespace AlgorithmAnalysis.Dominance
open Bucket Search Condensation Measured Finset
variable {n : ℕ} {a : Row n} {s u v x y : V n} {test : Test n}

inductive Work | pop | candidate
abbrev Parents (n : ℕ) := V n → Option (V n)

def choose (test : Test n) (s v : V n) : List (V n) → Measured Work (V n)
  | [] => .pure s
  | x::xs => (choose test s v xs).bind fun r =>
    tick Work (if x ≠ v ∧ test x v ∧ test r x then x else r)

theorem Accurate.choose_spec (h : Accurate a s test) (live : Path a s v) (other : s ≠ v)
    (xs : List (V n)) :
    let r := choose test s v xs
    r.cost = xs.length ∧ Dom a s r.value v ∧ r.value ≠ v ∧
      ∀ x ∈ xs, x ≠ v → Dom a s x v → Dom a s x r.value := by
  induction xs with
  | nil => exact ⟨rfl,root live,other,by simp⟩
  | cons x xs ih =>
    obtain ⟨c,b,e,r⟩ := ih
    simp only [choose,Measured.bind,tick,c,List.length_cons,h _ _]
    split
    next p =>
      refine ⟨trivial,(h _ _).mp p.2.1,p.1,fun y m ny d => ?_⟩
      rcases List.mem_cons.mp m with rfl|l
      · exact refl d.live
      · exact (r y l ny d).trans ((h _ _).mp p.2.2)
    next p =>
      refine ⟨trivial,b,e,fun y m ny d => ?_⟩
      rcases List.mem_cons.mp m with rfl|l
      · exact (d.chain b).resolve_right (fun no => p ⟨ny,(h _ _).mpr d,(h _ _).mpr no⟩)
      · exact r y l ny d

def parent (test : Test n) (s v : V n) : Measured Work (Option (V n)) :=
  if v=s then .pure (some s) else if test v v then
    (choose test s v (List.finRange n)).map some
  else .pure none

def Immediate (a : Row n) (s u v : V n) :=
  Dom a s u v ∧ u ≠ v ∧ ∀ x, x ≠ v → Dom a s x v → Dom a s x u

def Entry (a : Row n) (s v : V n) : Option (V n) → Prop
  | none => ¬Path a s v
  | some u => if v=s then u=s else Immediate a s u v

theorem Accurate.parent_spec (h : Accurate a s test) (v : V n) :
    (parent test s v).Ensures n (Entry a s v) := by
  rw [parent]
  split
  next e => exact ⟨Nat.zero_le _,by simp [Measured.pure,Entry,e]⟩
  next ne =>
    split
    next m =>
      obtain ⟨c,u,b,k⟩ := h.choose_spec ((h _ _).mp m).1 (Ne.symm ne) (List.finRange n)
      rw [List.length_finRange] at c
      simp only [Measured.map,Entry,ite_eq_right ne,Ensures]
      exact ⟨c.le,u,b,fun x => k _ (List.mem_finRange x)⟩
    next no => exact ⟨Nat.zero_le _,fun l => no ((h _ _).mpr (refl l))⟩

def solve (a : Row n) (s : V n) :=
  ((classify a s).reprice Work 1).bind fun t => tabulate (parent t s)

def Tree (a : Row n) (s : V n) (p : Parents n) := ∀ v, Entry a s v (p v)

theorem solve_spec (a : Row n) (s : V n) :
    (solve a s).Ensures ((n+1)*(1+arcs a)+n*n) (Tree a s) := by
  apply ((classify_spec a s).reprice Work 1).weaken (Nat.one_mul _).le (fun _ h => h) |>.bind
  intro t h
  have e := tabulate_spec (parent t s) (fun _ => n) (Entry a s) h.parent_spec
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at e
  exact e

variable {p : Parents n}

def next (p : Parents n) (v : V n) := (p v).getD v

theorem Tree.missing (t : Tree a s p) (v : V n) : p v = none ↔ ¬Path a s v := by
  have h := t v
  cases e : p v with
  | none => rw [e] at h; exact iff_of_true rfl h
  | some u =>
    rw [e,Entry] at h
    refine iff_of_false (by simp) (fun no => no ?_)
    split at h
    next eq => subst v; exact .root
    · exact h.1.1

theorem Tree.source (t : Tree a s p) : p s = some s := by
  have h := t s
  cases e : p s with
  | none => exact ((t.missing _).mp e .root).elim
  | some u => simpa [e,Entry] using h

theorem Tree.immediate (t : Tree a s p) (live : Path a s v) (other : v ≠ s) :
    Immediate a s (next p v) v := by
  have h := t v
  cases e : p v with
  | none => exact ((t.missing _).mp e live).elim
  | some u => simpa [e,Entry,other,next] using h

theorem Tree.step (t : Tree a s p) (live : Path a s v) : Dom a s (next p v) v := by
  by_cases e : v=s
  · subst v; simpa [next,t.source] using (refl live)
  · exact (t.immediate live e).1

theorem Tree.ancestor (t : Tree a s p) (live : Path a s v) (u : V n) :
    Lifting.ancestor (next p) v u ↔ Dom a s u v := by
  constructor
  · rintro ⟨j,rfl⟩
    induction j with
    | zero => exact refl live
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (t.step ih.live).trans ih
  · classical
    let ds := fun z => univ.filter (fun x => Dom a s x z)
    have mem (x z) : x ∈ ds z ↔ Dom a s x z := by simp [ds]
    have aux (k : ℕ) (v : V n) (bound : (ds v).card ≤ k) (h : Dom a s u v) :
        Lifting.ancestor (next p) v u := by
      induction k generalizing v with
      | zero =>
        have := card_pos.mpr ⟨_,(mem _ _).mpr h⟩
        omega
      | succ k ih =>
        by_cases e : u=v
        · subst u; exact ⟨0,rfl⟩
        have ne : v ≠ s := by
          rintro rfl
          exact e (h.antisymm (root h.live))
        obtain ⟨d,b,r⟩ := t.immediate h.1 ne
        have sub : ds (next p v) ⊆ ds v := fun x m =>
          (mem _ _).mpr (((mem _ _).mp m).trans d)
        have lt := card_lt_card ((ssubset_iff_of_subset sub).mpr
          ⟨v,(mem _ _).mpr (refl h.1),fun m => b (d.antisymm ((mem _ _).mp m))⟩)
        obtain ⟨j,q⟩ := ih _ (by omega) (r u e h)
        exact ⟨j+1,q⟩
    exact aux _ v le_rfl

end AlgorithmAnalysis.Dominance
