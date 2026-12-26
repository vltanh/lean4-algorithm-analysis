module
public import AlgorithmAnalysis.Graphs.Traversal.Rank
public import AlgorithmAnalysis.Graphs.Paths.DAG

/-!
# Widest and minimax paths

A threshold query asks whether some walk has every arc weight above a lower
bound or below an upper bound. Search the finite set of arc weights. A successful
nonempty walk can always tighten its threshold to a weight attained on the walk.
-/

@[expose] public section

namespace AlgorithmAnalysis.Bottleneck
open Closure Search Finset
variable {n : ℕ} {g : Input n} {s t : Fin n} {b c : ℤ}

def above (g : Input n) (b : ℤ) : Bucket.Row n :=
  fun x => (List.finRange n).filter fun y => (g x y).any (b ≤ ·)

def below (g : Input n) (b : ℤ) : Bucket.Row n :=
  fun x => (List.finRange n).filter fun y => (g x y).any (· ≤ b)

def weights (g : Input n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).filterMap (g x)

def feasible (g : Input n) (s t : Fin n) :=
  ((weights g).filter fun z => reach (above g z) s t).toFinset

/-- For equal endpoints the empty walk satisfies every threshold. -/
inductive Answer
  | emptyWalk
  | unreachable
  | bound (z : ℤ)
  deriving DecidableEq, Repr

open Answer

def widest (g : Input n) (s t : Fin n) :=
  if s = t then emptyWalk else
    let f := feasible g s t
    if h : f.Nonempty then bound (f.max' h) else unreachable

def minimax (g : Input n) (s t : Fin n) :=
  match widest (negateWeights g) s t with
  | bound z => bound (-z)
  | a => a

theorem above_iff {x y : Fin n} : y ∈ above g b x ↔ ∃ w, g x y = some w ∧ b ≤ w := by
  cases h : g x y <;> simp [above, h]

theorem weaken (h : b ≤ c) (p : Path (above g c) s t) : Path (above g b) s t := by
  induction p with
  | root => exact .root
  | step _ e ih =>
    obtain ⟨w, eq, le⟩ := above_iff.mp e
    exact .step ih (above_iff.mpr ⟨w, eq, h.trans le⟩)

theorem tighten (p : Path (above g b) s t) :
    s = t ∨ ∃ c ∈ weights g, b ≤ c ∧ Path (above g c) s t := by
  induction p with
  | root => exact .inl rfl
  | @step x y _ e ih =>
    obtain ⟨w, eq, le⟩ := above_iff.mp e
    have mem : w ∈ weights g := List.mem_flatMap.mpr
      ⟨x, List.mem_finRange _, List.mem_filterMap.mpr ⟨y, List.mem_finRange _, eq⟩⟩
    right
    rcases ih with rfl | ⟨c, hc, l, q⟩
    · exact ⟨w, mem, le, .step .root (above_iff.mpr ⟨w, eq, le_rfl⟩)⟩
    rcases le_total w c with h | h
    · exact ⟨w, mem, le, .step (weaken h q) (above_iff.mpr ⟨w, eq, le_rfl⟩)⟩
    exact ⟨c, hc, l, .step q (above_iff.mpr ⟨w, eq, h⟩)⟩

def accepts (r : Answer) (test : ℤ → Prop) : Prop :=
  match r with
  | emptyWalk => True
  | unreachable => False
  | bound z => test z

theorem widest_iff (g : Input n) (s t : Fin n) (b : ℤ) :
    accepts (widest g s t) (b ≤ ·) ↔ Path (above g b) s t := by
  have mem (z) : z ∈ feasible g s t ↔ z ∈ weights g ∧ Path (above g z) s t := by
    simp [feasible, reach_iff]
  unfold widest
  split
  next eq => subst t; exact iff_of_true trivial .root
  next ne =>
    dsimp only
    split
    next h =>
      refine ⟨fun l => weaken l ((mem _).mp (max'_mem _ h)).2, fun p => ?_⟩
      obtain ⟨c, hc, le, q⟩ := (tighten p).resolve_left ne
      exact le.trans (le_max' _ c ((mem c).mpr ⟨hc, q⟩))
    next h =>
      refine ⟨False.elim, fun p => ?_⟩
      obtain ⟨c, hc, _, q⟩ := (tighten p).resolve_left ne
      exact h ⟨c, (mem _).mpr ⟨hc, q⟩⟩

theorem minimax_iff (g : Input n) (s t : Fin n) (b : ℤ) :
    accepts (minimax g s t) (· ≤ b) ↔ Path (below g b) s t := by
  have eq : below g b = above (negateWeights g) (-b) := by
    funext x
    apply List.filter_congr
    intro y _
    cases h : g x y <;> simp [negateWeights, h]
  rw [eq, ← widest_iff]
  unfold minimax
  cases widest (negateWeights g) s t <;> simp [accepts]; omega

/-- A finite optimum also yields a separating side. Every arc leaving
the vertices reached at the next higher threshold has weight at most b. -/
theorem separating_cut (h : widest g s t = bound b) :
    let side := reach (above g (b + 1)) s
    side s ∧ ¬side t ∧ ∀ x y w, side x → ¬side y → g x y = some w → w ≤ b := by
  intro side
  refine ⟨(reach_iff _ _ _).mpr .root, ?_, ?_⟩
  · intro r
    have e := (widest_iff g s t (b + 1)).mpr ((reach_iff _ _ _).mp r)
    simp [h, accepts] at e
  · intro x y w hx hy e
    by_contra! lt
    exact hy ((reach_iff _ _ _).mpr (.step ((reach_iff _ _ _).mp hx)
      (above_iff.mpr ⟨w, e, lt⟩)))

end AlgorithmAnalysis.Bottleneck
