module
public import AlgorithmAnalysis.Graphs.Flow.Levels

@[expose] public section
namespace AlgorithmAnalysis.Flow
open Finset
variable {n : ℕ} {s t x y : Fin n} {c f g : Mat n} {d : Dist n} {w l : ℤ} {k : ℕ}

def predV (c f : Mat n) (d : Dist n) (x : Fin n) (k : ℕ) :=
  ((List.finRange n).find? fun i => d i = k ∧ f i x < c i x).getD x

theorem good_pred (h : dist c f s x = k+1) (b : k+1 < n) :
    let y := predV c f (dist c f s) x k
    dist c f s y = k ∧ f y x < c y x := by
  obtain ⟨i,u,v⟩ := from_level (finite h b)
  unfold predV
  cases e : (List.finRange n).find? (fun j => decide (dist c f s j = k ∧ f j x < c j x)) with
  | none =>
    exact (List.find?_eq_none.mp e i (List.mem_finRange i) (decide_eq_true ⟨dist_eq u,v⟩)).elim
  | some y =>
    have a := List.find?_some e
    exact of_decide_eq_true a

def route (c f : Mat n) (d : Dist n) : ℕ → Fin n → ℤ → ℤ × Mat n
  | 0, _, limit => (limit,f)
  | k+1, x, limit =>
    let y := predV c f d x k
    let (a,r) := route c f d k y (min limit (c y x - f y x))
    (a,push r y x a)

theorem push_eq (g : Mat n) (x y : Fin n) (w : ℤ) (i j : Fin n) :
    push g x y w i j =
    if i = x then (if j = y then g i j + w else g i j)
    else if i = y then (if j = x then g i j - w else g i j) else g i j := by
  by_cases h : i = x
  · simp [push,h]
  · by_cases k : i = y <;> simp_all [push]

theorem div_push (g : Mat n) (h : y ≠ x) (w : ℤ) (i : Fin n) :
    div (push g y x w) i = div g i + (if i = y then w else 0) - (if i = x then w else 0) := by
  unfold div
  by_cases e : i = y
  · subst i
    have k (j) : push g y x w y j = g y j + if j = x then w else 0 := by
      rw [push_eq]; split_ifs <;> simp_all
    simp [k,h,sum_add_distrib,sum_ite_eq']
  by_cases u : i = x
  · subst i
    have k (j) : push g y x w x j = g x j - if j = y then w else 0 := by
      rw [push_eq]; split_ifs <;> simp_all
    simp [k,h.symm,sum_sub_distrib,sum_ite_eq']
  simp [push_eq,e,u]

structure Progress (c f : Mat n) (d : Dist n) (s x : Fin n) (l w : ℤ) (g : Mat n) : Prop where
  pos : 0 < w
  small : w ≤ l
  arc : ∀ i j, g i j = -g j i ∧ g i j ≤ c i j
  level : ∀ i j, f i j < g i j → d j = d i + 1 ∧ d j ≤ d x
  bal : ∀ i, div g i = div f i + (if i = s then w else 0) - (if i = x then w else 0)
  full : w = l ∨ ∃ i j, d j = d i + 1 ∧ d j ≤ d x ∧ f i j < c i j ∧ g i j = c i j

theorem extend (F : Feasible c s t f) (H : d x = d y + 1)
    (P : Progress c f d s y (min l (c y x - f y x)) w g) :
    Progress c f d s x l w (push g y x w) := by
  have ne : y ≠ x := by rintro rfl; omega
  have eq : g y x = f y x := by
    have a := P.level y x
    have b := P.level x y
    have := (F.1 y x).1
    have := (P.arc y x).1
    omega
  have a := (le_min_iff.mp P.small).1
  have b := (le_min_iff.mp P.small).2
  have c0 := P.pos
  refine ⟨c0,a,?_,?_,?_,?_⟩
  · intro i j
    rw [push_eq,push_eq]
    have z := (P.arc i j).1
    have m := (P.arc i j).2
    have up : i = y → j = x → g i j + w ≤ c i j := by rintro rfl rfl; omega
    split_ifs <;> omega
  · intro i j
    rw [push_eq]
    split_ifs
    all_goals first
      | (subst i; subst j; exact fun _ => ⟨H,le_rfl⟩)
      | (have := P.level i j; omega)
  · intro i
    rw [div_push g ne,P.bal]
    omega
  · rcases P.full with h|⟨i,j,u,v,o,p⟩
    · by_cases m : w = l
      · exact .inl m
      · have r : w = c y x - f y x := by omega
        exact .inr ⟨y,x,H,le_rfl,by omega,by rw [push_eq]; simp [eq,r]⟩
    · have i' : i ≠ x := by rintro rfl; omega
      have j' : j ≠ x := by rintro rfl; omega
      exact .inr ⟨i,j,u,by omega,o,by rw [push_eq]; simp [i',j',p]⟩

theorem route_spec (F : Feasible c s t f) (h : dist c f s x = k) (b : k < n) (pos : 0 < l) :
    let z := route c f (dist c f s) k x l
    Progress c f (dist c f s) s x l z.1 z.2 := by
  induction k generalizing x l with
  | zero =>
    have := zero_level h
    subst x
    simp only [route]
    exact ⟨pos,le_rfl,F.1,by simp,by intro i; simp,.inl rfl⟩
  | succ k ih =>
    let y := predV c f (dist c f s) x k
    obtain ⟨a,u⟩ := good_pred h b
    have Q := ih (x := y) (l := min l (c y x - f y x)) a (by omega)
      (lt_min pos (sub_pos.mpr u))
    have H : dist c f s x = dist c f s y + 1 := h.trans (congrArg Nat.succ a.symm)
    simp only [route]
    exact extend F H Q
end AlgorithmAnalysis.Flow
