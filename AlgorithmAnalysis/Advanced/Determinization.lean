module
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-! Exact determinization blow-up for the kth symbol from the right. -/

@[expose] public section
namespace AlgorithmAnalysis.LastBit
variable {k : ℕ}

def prev (i : Fin k) : Fin k := ⟨i.val - 1, by omega⟩

def guess (last : Fin k) : NFA Bool (Option (Fin k)) where
  start := {none}
  accept := {some last}
  step s b := {t | match t with
    | none => s = none
    | some i => if i.val = 0 then s = none ∧ b = true else s = some (prev i)}

def shift (last : Fin k) : DFA Bool (Fin k → Bool) where
  start := fun _ => false
  accept := {x | x last = true}
  step x b i := if i.val = 0 then b else x (prev i)

variable (last : Fin k)

theorem simulation (w : List Bool) :
    none ∈ (guess last).eval w ∧
    ∀ i, some i ∈ (guess last).eval w ↔ (shift last).eval w i = true := by
  induction w using List.reverseRecOn with
  | nil => simp [guess, shift]
  | append_singleton w b ih =>
    rw [NFA.eval_append_singleton, DFA.eval_append_singleton]
    constructor
    · exact NFA.mem_stepSet.mpr ⟨none,ih.1,rfl⟩
    intro i
    rw [NFA.mem_stepSet]
    change (∃ s ∈ (guess last).eval w,
      if i.val = 0 then s = none ∧ b = true else s = some (prev i)) ↔
      (if i.val = 0 then b else (shift last).eval w (prev i)) = true
    by_cases z : i.val = 0 <;> simp [z, ih.1, ih.2]

theorem equivalent : (guess last).accepts = (shift last).accepts := by
  ext w
  rw [DFA.mem_accepts]
  change (∃ s ∈ ({some last} : Set _), s ∈ (guess last).eval w) ↔
    (shift last).eval w last = true
  simp [(simulation last w).2]

theorem history (w : List Bool) (i : Fin k) :
    (shift last).eval w i = true ↔ w.reverse[i.val]? = some true := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [shift]
  | append_singleton w b ih =>
    rw [DFA.eval_append_singleton, List.reverse_append]
    change (if i.val = 0 then b else (shift last).eval w (prev i)) = true ↔
      (b :: w.reverse)[i.val]? = some true
    split
    · rename_i h
      simp [h]
    · have h : i.val = (prev i).val + 1 := by unfold prev; dsimp; omega
      rw [h, List.getElem?_cons_succ, ih]

def word (x : Fin k → Bool) := (List.ofFn x).reverse

theorem readout (hl : last.val + 1 = k) (x : Fin k → Bool) (i : Fin k) :
    word x ++ List.replicate (last.val-i.val) false ∈ (guess last).accepts ↔ x i = true := by
  rw [equivalent, DFA.mem_accepts]
  change (shift last).eval _ last = true ↔ _
  rw [history, List.reverse_append, List.getElem?_append_right (by simp)]
  simp [word, show last.val - (last.val-i.val) = i.val by omega, i.isLt]

theorem lower {σ : Type} [Fintype σ] (hl : last.val + 1 = k)
    (d : DFA Bool σ) (hd : d.accepts = (guess last).accepts) :
    2^k ≤ Fintype.card σ := by
  have inj : Function.Injective (fun x => d.eval (word (k := k) x)) := by
    intro x y e
    funext i
    have h : x i = true ↔ y i = true := by
      rw [← readout last hl x i, ← readout last hl y i, ← hd, DFA.mem_accepts, DFA.mem_accepts]
      change d.eval (word x) = d.eval (word y) at e
      simp only [DFA.eval, DFA.evalFrom, List.foldl_append] at e ⊢
      rw [e]
    exact Bool.eq_iff_iff.mpr h
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem sharp (k : ℕ) (h : 0 < k) :
    ∃ (a : NFA Bool (Option (Fin k))) (d : DFA Bool (Fin k → Bool)),
      a.accepts = d.accepts ∧ Fintype.card (Option (Fin k)) = k+1 ∧
      Fintype.card (Fin k → Bool) = 2^k ∧
      ∀ {σ : Type} [Fintype σ] (d' : DFA Bool σ), d'.accepts = a.accepts →
        2^k ≤ Fintype.card σ := by
  let j : Fin k := ⟨k-1, by omega⟩
  exact ⟨guess j, shift j, equivalent j, by simp, by simp,
    fun {_} _ d' => lower j (by exact Nat.sub_add_cancel h) d'⟩

end AlgorithmAnalysis.LastBit
