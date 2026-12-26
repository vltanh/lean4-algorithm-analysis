module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! A vertex cover plus *any* list of odd-set inequalities. Sets may overlap,
and even sets, duplicates and the empty set are harmless. -/
namespace AlgorithmAnalysis.Matching
open Finset
variable {n : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev SetV (n : ℕ) := Finset (Fin n)
def touch (v : Fin n) (e : Fin n × Fin n) : ℕ :=
  (if v = e.1 then 1 else 0) + if v = e.2 then 1 else 0
def Valid (g : Graph n) (m : Edges n) :=
  (∀ e ∈ m, g e.1 e.2 = true) ∧ ∀ v, ∑ e ∈ m, touch v e ≤ 1
def incident (u : SetV n) (e : Fin n × Fin n) := ∑ v ∈ u, touch v e
def internal (u : SetV n) (e : Fin n × Fin n) : ℕ :=
  if e.1 ∈ u ∧ e.2 ∈ u then 1 else 0
def charge (b : List (SetV n)) (e : Fin n × Fin n) :=
  (b.map (fun u => internal u e)).sum
def price (b : List (SetV n)) := (b.map (fun u => u.card / 2)).sum
def Covers (g : Graph n) (u : SetV n) (b : List (SetV n)) :=
  ∀ x y, x ≠ y → g x y = true → 1 ≤ incident u (x,y) + charge b (x,y)
variable {g : Graph n} {m : Edges n}

theorem vertices (H : Valid g m) (u : SetV n) :
    ∑ e ∈ m, incident u e ≤ u.card := by
  unfold incident
  rw [sum_comm]
  simpa using sum_le_card_nsmul u (fun v => ∑ e ∈ m, touch v e) 1 (fun v _ => H.2 v)

theorem odd (H : Valid g m) (u : SetV n) :
    ∑ e ∈ m, internal u e ≤ u.card / 2 := by
  apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
  rw [Nat.mul_two,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (vertices H u)
  intro e _
  simp only [internal,incident,touch,sum_add_distrib]
  split
  next h => simp [h.1,h.2]
  next => simp

theorem sets (H : Valid g m) (b : List (SetV n)) :
    ∑ e ∈ m, charge b e ≤ price b := by
  induction b with
  | nil => simp [charge,price]
  | cons u b ih =>
    simp only [charge,price,List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (odd H u) ih

theorem duality (H : Valid g m) {u : SetV n} {b : List (SetV n)} (C : Covers g u b) :
    m.card ≤ u.card + price b := by
  have h := add_le_add (vertices H u) (sets H b)
  rw [← sum_add_distrib] at h
  have t : ∑ _e ∈ m, (1:ℕ) ≤ u.card + price b := by
    apply le_trans _ h
    apply sum_le_sum
    rintro ⟨x,y⟩ e
    have ne : x ≠ y := by
      rintro rfl
      have r := le_trans (single_le_sum (f := touch x) (fun _ _ => Nat.zero_le _) e) (H.2 x)
      simp [touch] at r
    exact C x y ne (H.1 _ e)
  simpa using t

structure Result (n : ℕ) where
  edges : Edges n
  cover : SetV n
  blocks : List (SetV n)

def Tight (g : Graph n) (r : Result n) :=
  Valid g r.edges ∧ Covers g r.cover r.blocks ∧ r.edges.card = r.cover.card + price r.blocks
instance (g : Graph n) (r : Result n) : Decidable (Tight g r) := by
  unfold Tight Valid Covers; infer_instance

def Optimal (g : Graph n) (m : Edges n) := Valid g m ∧ ∀ e, Valid g e → e.card ≤ m.card
theorem verified {r : Result n} (h : Tight g r) : Optimal g r.edges :=
  ⟨h.1,fun _ v => (duality v h.2.1).trans_eq h.2.2.symm⟩

def solve (g : Graph n) (r : Result n) : Option {e : Edges n // Optimal g e} :=
  if h : Tight g r then some ⟨_,verified h⟩ else none

abbrev Mate (n : ℕ) := Fin n → Option (Fin n)
def pairs (m : Mate n) : Edges n := univ.filter fun e => e.1 < e.2 ∧ m e.1 = some e.2
def adj (g : Graph n) (x : Fin n) : List (Fin n) := (List.finRange n).filter (g x)

/-- The final alternating search supplies an odd-set cover by deleting
neighbors outside the even set and taking the remaining components. -/
def barrier (g : Graph n) (m : Mate n) (even : Fin n → Bool) : Result n := Id.run do
  let u := univ.filter fun x => even x = false ∧ ∃ y, g x y = true ∧ even y = true
  let a := adj fun x y => g x y && x ∉ u && y ∉ u
  let mut seen := u
  let mut blocks := []
  for x in List.finRange n do
    if x ∉ seen then
      let r := (Bucket.dfs a [x]).1
      let b := univ.filter fun y => r[y].isSome
      seen := seen ∪ b
      if 1 < b.card then blocks := b :: blocks
  return ⟨pairs m,u,blocks⟩

end AlgorithmAnalysis.Matching
