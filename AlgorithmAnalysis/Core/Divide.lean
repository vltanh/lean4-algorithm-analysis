module
public import AlgorithmAnalysis.Core.Cost

/-!
# Ranked recursion with measured local work

A plan may return immediately, make a recursive call and transform its
answer, or combine independent subproblems. Rank witnesses ensure termination.
The rule for each node may use facts about child results to bound the work
of combining them.
-/

@[expose] public section
namespace AlgorithmAnalysis.Divide

inductive Plan (u X Y : Type) (rank : X → Nat) (x : X) where
  | done (answer : Y)
  | recur (l : X) (lt : rank l < rank x) (finish : Y → Measured u Y)
  | fork (l r : X) (left : rank l < rank x) (right : rank r < rank x)
      (join : Y → Y → Measured u Y)

abbrev Rule (u X Y : Type) (rank : X → Nat) := (x : X) → Measured u (Plan u X Y rank x)

variable {u X Y : Type} {rank : X → Nat}

def solve (rule : Rule u X Y rank) (x : X) : Measured u Y :=
  (rule x).bind fun
    | .done y => .pure y
    | .recur l _ finish => (solve rule l).bind finish
    | .fork l r _ _ join => (solve rule l).bind fun a => (solve rule r).bind (join a)
termination_by rank x

def Plan.Local (post : X → Y → Prop) (budget : X → Nat)
    {x : X} (work : Nat) : Plan u X Y rank x → Prop
  | .done y => work ≤ budget x ∧ post x y
  | .recur l _ finish => ∀ a, post l a →
      work + budget l + (finish a).cost ≤ budget x ∧ post x (finish a).value
  | .fork l r _ _ join => ∀ a b, post l a → post r b →
      work + budget l + budget r + (join a b).cost ≤ budget x ∧ post x (join a b).value

/-- The predicate can relate the result to its exact cost. -/
def Plan.Preserves (P : X → Measured u Y → Prop)
    {x : X} (work : Nat) : Plan u X Y rank x → Prop
  | .done y => P x ⟨y,work⟩
  | .recur l _ finish => ∀ a, P l a →
      P x ⟨(finish a.value).value,work + (a.cost + (finish a.value).cost)⟩
  | .fork l r _ _ join => ∀ a b, P l a → P r b →
      P x ⟨(join a.value b.value).value,work + (a.cost + (b.cost + (join a.value b.value).cost))⟩

theorem solve_rel (rule : Rule u X Y rank) (P : X → Measured u Y → Prop)
    (step : ∀ x, (rule x).value.Preserves P (rule x).cost) (x : X) :
    P x (solve rule x) := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    have here := step x
    rw [solve]
    simp only [Measured.bind]
    cases eq : (rule x).value with
    | done y =>
      rw [eq] at here
      simpa only [Plan.Preserves,Measured.pure,Nat.add_zero] using here
    | recur l lt finish =>
      rw [eq] at here
      exact here _ (ih l lt)
    | fork l r left right join =>
      rw [eq] at here
      exact here _ _ (ih l left) (ih r right)

theorem solve_spec (rule : Rule u X Y rank) (post : X → Y → Prop) (budget : X → Nat)
    (step : ∀ x, (rule x).value.Local post budget (rule x).cost) (x : X) :
    (solve rule x).Ensures (budget x) (post x) := by
  apply solve_rel rule (fun z y => y.Ensures (budget z) (post z)) _ x
  intro z
  have here := step z
  cases eq : (rule z).value with
  | done y => rw [eq] at here; exact here
  | recur l lt finish =>
    rw [eq] at here
    intro a ha
    obtain ⟨cl,pl⟩ := ha
    obtain ⟨bound,hp⟩ := here _ pl
    exact ⟨by dsimp; omega,hp⟩
  | fork l r left right join =>
    rw [eq] at here
    intro a b ha hb
    obtain ⟨cl,pl⟩ := ha
    obtain ⟨cr,pr⟩ := hb
    obtain ⟨bound,hp⟩ := here _ _ pl pr
    exact ⟨by dsimp; omega,hp⟩

end AlgorithmAnalysis.Divide
