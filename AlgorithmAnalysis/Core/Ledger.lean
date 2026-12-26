module
public import AlgorithmAnalysis.Core.Cost

/-!
# Potential accounting through an abstract state

The abstract fold computes a reference result and a budget. Each step
can price its action using the abstract state at entry. The final potential
stays in the balance so another sequence can start from the resulting state.
-/

@[expose] public section
namespace AlgorithmAnalysis.Measured
variable {A S V u : Type}

theorem fold_append (step : S → A → Measured u S) (s : S) (l r : List A) :
    fold step s (l ++ r) = (fold step s l).bind fun t => fold step t r := by
  induction l generalizing s with
  | nil => simp [fold, pure, bind]
  | cons a l ih => simp [fold, bind, ih, Nat.add_assoc]

theorem simulate_exact (step : S → A → Measured u S) (view : S → V) (next : V → A → V)
    (inv : S → Prop) (bank : S → Nat) (charge : V → A → Nat)
    (localStep : ∀ s a, inv s → view (step s a).value = next (view s) a ∧
      inv (step s a).value ∧ (step s a).cost + bank (step s a).value = bank s + charge (view s) a)
    (s : S) (ok : inv s) (l : List A) :
    let z := fold step s l
    let r := fold (fun v a => (⟨next v a,charge v a⟩ : Measured u V)) (view s) l
    view z.value = r.value ∧ inv z.value ∧ z.cost + bank z.value = bank s + r.cost := by
  induction l generalizing s with
  | nil => exact ⟨rfl, ok, by simp [fold, pure]⟩
  | cons a l ih =>
    obtain ⟨eq, valid, balance⟩ := localStep s a ok
    obtain ⟨same, keep, cost⟩ := ih _ valid
    simp only [fold, bind, ← eq]
    exact ⟨same, keep, by omega⟩

theorem simulate_exact_list (step : S → A → Measured u S) (view : S → V) (next : V → A → V)
    (inv : S → Prop) (bank : S → Nat) (charge : A → Nat)
    (localStep : ∀ s a, inv s → view (step s a).value = next (view s) a ∧
      inv (step s a).value ∧ (step s a).cost + bank (step s a).value = bank s + charge a)
    (s : S) (ok : inv s) (l : List A) :
    let z := fold step s l
    view z.value = l.foldl next (view s) ∧ inv z.value ∧
      z.cost + bank z.value = bank s + (l.map charge).sum := by
  have h := simulate_exact step view next inv bank (fun _ a => charge a) localStep s ok l
  simp only [fold_exact (fun v a => (⟨next v a,charge a⟩ : Measured u V))
    next charge (fun _ _ => rfl)] at h
  exact h

theorem simulate_bound (step : S → A → Measured u S) (view : S → V) (next : V → A → V)
    (inv : S → Prop) (bank : S → Nat) (charge : V → A → Nat)
    (localStep : ∀ s a, inv s → view (step s a).value = next (view s) a ∧
      inv (step s a).value ∧ (step s a).cost + bank (step s a).value ≤ bank s + charge (view s) a)
    (s : S) (ok : inv s) (l : List A) :
    let z := fold step s l
    let r := fold (fun v a => (⟨next v a,charge v a⟩ : Measured u V)) (view s) l
    view z.value = r.value ∧ inv z.value ∧ z.cost + bank z.value ≤ bank s + r.cost := by
  induction l generalizing s with
  | nil => exact ⟨rfl, ok, by simp [fold, pure]⟩
  | cons a l ih =>
    obtain ⟨eq, valid, balance⟩ := localStep s a ok
    obtain ⟨same, keep, cost⟩ := ih _ valid
    simp only [fold, bind, ← eq]
    exact ⟨same, keep, by omega⟩

theorem simulate_bound_list (step : S → A → Measured u S) (view : S → V) (next : V → A → V)
    (inv : S → Prop) (bank : S → Nat) (charge : A → Nat)
    (localStep : ∀ s a, inv s → view (step s a).value = next (view s) a ∧
      inv (step s a).value ∧ (step s a).cost + bank (step s a).value ≤ bank s + charge a)
    (s : S) (ok : inv s) (l : List A) :
    let z := fold step s l
    view z.value = l.foldl next (view s) ∧ inv z.value ∧
      z.cost + bank z.value ≤ bank s + (l.map charge).sum := by
  have h := simulate_bound step view next inv bank (fun _ a => charge a) localStep s ok l
  simp only [fold_exact (fun v a => (⟨next v a,charge a⟩ : Measured u V))
    next charge (fun _ _ => rfl)] at h
  exact h

end AlgorithmAnalysis.Measured
