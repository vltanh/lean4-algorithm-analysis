module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Pair and triple sums on sorted sequences

The left cursor reads a list in order and the right cursor reads its reversal.
The distance between the cursors prevents reuse of a position. Distinct positions
may have equal keys. A probe forms the sum at the current endpoints. Reversal
and arithmetic on the target are outside the probe count.
-/

@[expose] public section
namespace AlgorithmAnalysis.TwoPointers
open Measured

inductive Probe where | endpoints

def Answers {α : Type} (P : α → Prop) : Option α → Prop
  | some x => P x
  | none => ∀ x, ¬ P x

theorem Answers.congr {α : Type} {P Q : α → Prop} {x : Option α}
    (h : Answers P x) (eq : ∀ a, Q a ↔ P a) : Answers Q x := by
  cases x with
  | some a => exact (eq a).mpr h
  | none => exact fun a w => h a ((eq a).mp w)

def Pair (target : ℤ) (xs : List ℤ) (p : ℤ × ℤ) :=
  p.1 + p.2 = target ∧ [p.1,p.2].Sublist xs

def seek (target : ℤ) : Nat → List ℤ → List ℤ → Measured Probe (Option (ℤ × ℤ))
  | k + 1, a :: xs, b :: ys => (pay Probe 1).bind fun _ =>
    let s := a + b
    if s < target then seek target k xs (b :: ys)
    else if target < s then seek target k (a :: xs) ys
    else Measured.pure (some (a,b))
  | _, _, _ => Measured.pure none

private theorem skipFirst {a : ℤ} {xs : List ℤ} {target : ℤ}
    (h : ∀ b ∈ xs, a + b ≠ target) (p : ℤ × ℤ) :
    Pair target (a :: xs) p ↔ Pair target xs p := by
  refine ⟨fun ⟨s,sub⟩ => ⟨s,?_⟩, fun ⟨s,sub⟩ => ⟨s,sub.cons _⟩⟩
  rcases List.sublist_cons_iff.mp sub with t | ⟨l, e, t⟩
  · exact t
  obtain ⟨ha,rfl⟩ := List.cons.inj e
  exact (h _ (List.singleton_sublist.mp t) (ha ▸ s)).elim

private theorem mirror (target : ℤ) (xs : List ℤ) (p : ℤ × ℤ) :
    Pair target xs p ↔ Pair target xs.reverse p.swap := by
  have h := List.reverse_sublist (l₁ := [p.1,p.2]) (l₂ := xs)
  simp [Pair, Int.add_comm, show [p.2,p.1].Sublist xs.reverse ↔ [p.1,p.2].Sublist xs
    from h]

private theorem skipLast {a : ℤ} {xs : List ℤ} {target : ℤ}
    (h : ∀ b ∈ xs, b + a ≠ target) (p : ℤ × ℤ) :
    Pair target (xs ++ [a]) p ↔ Pair target xs p := by
  rw [mirror, mirror target xs, List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact skipFirst (by intro b hb; rw [Int.add_comm]; exact h b (List.mem_reverse.mp hb)) _

theorem seek_spec (target : ℤ) (k : Nat) (xs left right : List ℤ) (len : xs.length = k+1)
    (sorted : xs.Pairwise (· ≤ ·)) :
    Answers (Pair target xs) (seek target k (xs ++ left) (xs.reverse ++ right)).value := by
  induction k generalizing xs left right with
  | zero =>
    simp only [seek, Measured.pure, Answers]
    intro p h
    have := h.2.length_le
    simp [len] at this
  | succ k ih =>
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by rintro rfl; simp at len)
    obtain ⟨b, midRev, h⟩ := List.exists_cons_of_ne_nil (l := rest.reverse)
      (by intro e; have := congrArg List.length e; simp at this; simp [this] at len)
    let mid := midRev.reverse
    have shape : rest = mid ++ [b] := by
      simpa [mid] using congrArg List.reverse h
    rw [shape] at len sorted ⊢
    have small := (List.pairwise_cons.mp sorted).2
    have large : (a :: mid).Pairwise (· ≤ ·) :=
      ((List.pairwise_append (l₁ := a :: mid) (l₂ := [b]) (R := (· ≤ ·))).mp sorted).1
    have bound : ∀ x ∈ a :: mid, x ≤ b := fun x hx =>
      ((List.pairwise_append (l₁ := a :: mid) (l₂ := [b]) (R := (· ≤ ·))).mp sorted).2.2 x hx b (by simp)
    simp at len
    simp [seek, Measured.bind]
    by_cases lt : a + b < target
    · rw [ite_eq_left lt]
      have ok := ih (mid ++ [b]) left (a :: right) (by simp; omega) small
      simp at ok
      apply ok.congr
      apply skipFirst
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := bound x (by simp [h])
        omega
      · simp at h
        omega
    · rw [ite_eq_right lt]
      by_cases gt : target < a + b
      · rw [ite_eq_left gt]
        have ok := ih (a :: mid) (b :: left) right (by simp; omega) large
        simp at ok
        apply ok.congr
        exact skipLast (xs := a :: mid) (a := b) (by
          intro x hx
          have := (List.pairwise_cons.mp large).1
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · have := this _ h
            omega)
      · rw [ite_eq_right gt]
        exact ⟨by omega, List.Sublist.cons_cons _ (List.singleton_sublist.mpr (by simp))⟩

theorem seek_cost (target : ℤ) (k : Nat) (left right : List ℤ)
    (hl : k ≤ left.length) (hr : k ≤ right.length) :
    (seek target k left right).cost ≤ k ∧
    ((seek target k left right).value = none → (seek target k left right).cost = k) := by
  induction k generalizing left right with
  | zero => simp [seek, Measured.pure]
  | succ k ih =>
    cases left with
    | nil => simp at hl
    | cons a xs =>
      cases right with
      | nil => simp at hr
      | cons b ys =>
        simp only [List.length_cons] at hl hr
        have l := ih xs (b :: ys) (by omega) (by simp; omega)
        have r := ih (a :: xs) ys (by simp; omega) (by omega)
        simp only [seek, Measured.bind, pay]
        split
        · exact ⟨by omega, fun h => by rw [l.2 h, Nat.add_comm]⟩
        · split
          · exact ⟨by omega, fun h => by rw [r.2 h, Nat.add_comm]⟩
          · simp [Measured.pure]

def pairSum (target : ℤ) (xs : List ℤ) := seek target (xs.length - 1) xs xs.reverse

theorem pairSum_spec (target : ℤ) {xs : List ℤ} (s : xs.Pairwise (· ≤ ·)) :
    Answers (Pair target xs) (pairSum target xs).value := by
  cases xs with
  | nil => simp [pairSum, seek, Measured.pure, Answers, Pair]
  | cons a xs => simpa [pairSum] using seek_spec target xs.length (a :: xs) [] [] rfl s

theorem pairSum_cost (target : ℤ) (xs : List ℤ) :
    (pairSum target xs).cost ≤ xs.length - 1 ∧
    ((pairSum target xs).value = none → (pairSum target xs).cost = xs.length - 1) :=
  seek_cost _ _ _ _ (Nat.sub_le _ _) (by simp)

def Triple (target : ℤ) (xs : List ℤ) (p : ℤ × ℤ × ℤ) :=
  p.1 + p.2.1 + p.2.2 = target ∧ [p.1,p.2.1,p.2.2].Sublist xs

def threeSum (target : ℤ) : List ℤ → Measured Probe (Option (ℤ × ℤ × ℤ))
  | [] => Measured.pure none
  | a :: xs => (pairSum (target - a) xs).bind fun
    | some p => Measured.pure (some (a,p))
    | none => threeSum target xs

theorem threeSum_spec (target : ℤ) {xs : List ℤ} (s : xs.Pairwise (· ≤ ·)) :
    Answers (Triple target xs) (threeSum target xs).value := by
  induction xs with
  | nil => simp [threeSum, Measured.pure, Answers, Triple]
  | cons a xs ih =>
    have sorted := (List.pairwise_cons.mp s).2
    have pair := pairSum_spec (target - a) sorted
    specialize ih sorted
    rw [threeSum, Measured.bind]
    cases h : (pairSum (target - a) xs).value with
    | some p =>
      rw [h] at pair
      obtain ⟨total, sub⟩ := pair
      exact ⟨by change a + p.1 + p.2 = target; omega, sub.cons_cons _⟩
    | none =>
      rw [h] at pair
      change Answers _ (threeSum target xs).value
      cases r : (threeSum target xs).value with
      | some p =>
        rw [r] at ih
        exact ⟨ih.1, ih.2.cons _⟩
      | none =>
        rw [r] at ih
        intro p hp
        obtain ⟨total, sub⟩ := hp
        rcases List.sublist_cons_iff.mp sub with sub | ⟨l,e,sub⟩
        · exact ih p ⟨total, sub⟩
        obtain ⟨h₁,rfl⟩ := List.cons.inj e
        exact pair p.2 ⟨by omega, sub⟩

theorem threeSum_cost (target : ℤ) (xs : List ℤ) :
    (threeSum target xs).cost ≤ (xs.length - 1).choose 2 ∧
    ((threeSum target xs).value = none →
      (threeSum target xs).cost = (xs.length - 1).choose 2) := by
  induction xs with
  | nil => simp [threeSum, Measured.pure]
  | cons a xs ih =>
    have eq : xs.length.choose 2 = (xs.length - 1) + (xs.length - 1).choose 2 := by
      cases xs.length with
      | zero => rfl
      | succ n => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_sub_one]
    obtain ⟨pc, pn⟩ := pairSum_cost (target - a) xs
    simp only [threeSum, Measured.bind, List.length_cons, Nat.add_sub_cancel, eq]
    cases h : (pairSum (target - a) xs).value with
    | none => exact ⟨Nat.add_le_add pc ih.1, fun no => by rw [pn h, ih.2 no]⟩
    | some p => simp [Measured.pure]; omega

theorem pairSum_sharp (n : ℕ) :
    (pairSum 1 (List.replicate n 0)).cost = n - 1 := by
  have h := pairSum_spec 1 (xs := List.replicate n 0) (by simp [List.pairwise_replicate])
  refine Eq.trans ((pairSum_cost _ _).2 ?_) (by simp)
  cases r : (pairSum 1 (List.replicate n 0)).value with
  | none => rfl
  | some p =>
    rw [r] at h
    have a := List.eq_of_mem_replicate (h.2.mem (a := p.1) (by simp))
    have b := List.eq_of_mem_replicate (h.2.mem (a := p.2) (by simp))
    have := h.1
    omega

theorem threeSum_sharp (n : ℕ) :
    (threeSum 1 (List.replicate n 0)).cost = (n - 1).choose 2 := by
  have h := threeSum_spec 1 (xs := List.replicate n 0) (by simp [List.pairwise_replicate])
  refine Eq.trans ((threeSum_cost _ _).2 ?_) (by simp)
  cases r : (threeSum 1 (List.replicate n 0)).value with
  | none => rfl
  | some p =>
    rw [r] at h
    have a := List.eq_of_mem_replicate (h.2.mem (a := p.1) (by simp))
    have b := List.eq_of_mem_replicate (h.2.mem (a := p.2.1) (by simp))
    have c := List.eq_of_mem_replicate (h.2.mem (a := p.2.2) (by simp))
    have := h.1
    omega

end AlgorithmAnalysis.TwoPointers
