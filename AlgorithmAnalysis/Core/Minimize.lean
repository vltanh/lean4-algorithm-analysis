module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Order.Basic

/-!
# Minimization over a list of possibly infeasible alternatives

Each attempt yields a candidate or no value. A trial is charged even
on failure. Ties favor earlier entries. Scoring and making a candidate
are outside this charge.
-/

@[expose] public section
namespace AlgorithmAnalysis.Minimize

inductive Trial | attempt

variable {α β γ : Type} [LinearOrder γ] (score : β → γ)

def better : Option β → Option β → Option β
  | none, y => y
  | x, none => x
  | some x, some y => if score x ≤ score y then some x else some y

def run (attempt : α → Option β) : List α → Measured Trial (Option β)
  | [] => pure none
  | x::xs => do
    let candidate ← Measured.tick Trial (attempt x)
    let best ← run attempt xs
    return better score candidate best

/-- A successful choice is attainable, and every attainable alternative
has a successful choice of no greater score. -/
structure Optimal (allowed : β → Prop) (out : Option β) : Prop where
  sound : ∀ y, out = some y → allowed y
  least : ∀ y, allowed y → ∃ z, out = some z ∧ score z ≤ score y

variable {score} {allowed : β → Prop} {out : Option β}

theorem Optimal.le (h : Optimal score allowed out) {x y : β}
    (chosen : out = some x) (other : allowed y) : score x ≤ score y := by
  obtain ⟨z,eq,le⟩ := h.least y other
  rw [chosen] at eq
  exact (Option.some.inj eq).symm ▸ le

theorem Optimal.none_iff (h : Optimal score allowed out) :
    out = none ↔ ¬ ∃ y, allowed y := by
  constructor
  · rintro missing ⟨y,ok⟩
    obtain ⟨_,eq,_⟩ := h.least y ok
    rw [missing] at eq
    contradiction
  · intro no
    cases e : out with
    | none => rfl
    | some x => exact False.elim (no ⟨x,h.sound x e⟩)

/-- A restricted search suffices when every admissible solution is
matched or improved by some candidate actually tried. -/
theorem Optimal.transfer {all : β → Prop} (h : Optimal score allowed out)
    (valid : ∀ x, allowed x → all x)
    (dominates : ∀ y, all y → ∃ x, allowed x ∧ score x ≤ score y) :
    Optimal score all out := by
  refine ⟨fun y hy => valid y (h.sound y hy),?_⟩
  intro y hy
  obtain ⟨x,hx,le⟩ := dominates y hy
  obtain ⟨z,hz,lb⟩ := h.least x hx
  exact ⟨z,hz,lb.trans le⟩

variable (score)
theorem better_spec {x y : Option β} :
    Optimal score (fun z => x = some z ∨ y = some z) (better score x y) := by
  cases x <;> cases y
  · exact ⟨by simp [better],by simp⟩
  · exact ⟨by simp [better],by simp [better]⟩
  · exact ⟨by simp [better],by simp [better]⟩
  · rename_i a b
    simp only [better]
    split
    · next h =>
      refine ⟨fun _ e => Or.inl e, ?_⟩
      intro z hz
      rcases hz with e | e <;> cases e
      · exact ⟨_,rfl,le_rfl⟩
      · exact ⟨_,rfl,h⟩
    · next h =>
      refine ⟨fun _ e => Or.inr e, ?_⟩
      intro z hz
      rcases hz with e | e <;> cases e
      · exact ⟨_,rfl,le_of_not_ge h⟩
      · exact ⟨_,rfl,le_rfl⟩

theorem run_spec (attempt : α → Option β) (xs : List α) :
    (run score attempt xs).cost = xs.length ∧
    Optimal score (fun y => ∃ x ∈ xs, attempt x = some y) (run score attempt xs).value := by
  induction xs with
  | nil => exact ⟨rfl,⟨by simp [run],by simp⟩⟩
  | cons x xs ih =>
    simp only [run,Measured.then_value,Measured.then_cost,Measured.return_cost,
      Measured.return_value,Measured.tick_value,Measured.tick_cost,List.length_cons]
    have b := better_spec (x := attempt x) (y := (run score attempt xs).value) score
    refine ⟨by rw [ih.1]; omega, ?_, ?_⟩
    · intro z hz
      rcases b.sound z hz with e | e
      · exact ⟨x,by simp,e⟩
      · obtain ⟨a,ha,eq⟩ := ih.2.sound _ e
        exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩
    · rintro z ⟨a,ha,eq⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact b.least _ (.inl eq)
      · obtain ⟨w,hw,le⟩ := ih.2.least z ⟨_,ha,eq⟩
        obtain ⟨t,ht,lt⟩ := b.least _ (.inr hw)
        exact ⟨t,ht,lt.trans le⟩

end AlgorithmAnalysis.Minimize
