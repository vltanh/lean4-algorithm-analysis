module
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

/-! A finite 3/2 bound for first-fit decreasing. An input ordered from
smallest to largest is processed from the right. Bins contain actual
items. The comparator can be any feasible packing of the same multiset. -/

@[expose] public section
namespace AlgorithmAnalysis.FirstFit

abbrev Packing := List (List ℕ)
def place (c x : ℕ) : Packing → Packing
  | [] => [[x]]
  | b::bs => if x+b.sum ≤ c then (x::b)::bs else b :: place c x bs

def pack (c : ℕ) : List ℕ → Packing
  | [] => []
  | x::xs => place c x (pack c xs)

def Valid (c : ℕ) (bs : Packing) := ∀ b ∈ bs, b.sum ≤ c ∧ b ≠ []

theorem insert_ok (c x : ℕ) (bs : Packing) (hx : x ≤ c) (h : Valid c bs) :
    Valid c (place c x bs) ∧ (place c x bs).flatten.Perm (x::bs.flatten) := by
  induction bs with
  | nil => simp [Valid,place,hx]
  | cons b bs ih =>
    have e := h b (by simp)
    obtain ⟨a,p⟩ := ih (fun y hy => h y (by simp [hy]))
    rw [place]
    split
    · rename_i g
      refine ⟨?_,by simp⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · simp [g]
      · exact h y (by simp [m])
    · constructor
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact e
        · exact a y m
      · simp only [List.flatten_cons]
        exact (p.append_left b).trans List.perm_middle

theorem feasible (c : ℕ) (xs : List ℕ) (ok : ∀ x ∈ xs, x ≤ c) :
    Valid c (pack c xs) ∧ (pack c xs).flatten.Perm xs := by
  induction xs with
  | nil => simp [Valid,pack]
  | cons x xs ih =>
    obtain ⟨v,p⟩ := ih (fun y hy => ok y (by simp [hy]))
    obtain ⟨e,r⟩ := insert_ok c x _ (ok x (by simp)) v
    exact ⟨e,r.trans (p.cons x)⟩

theorem opens (c x : ℕ) (bs : Packing) :
    (place c x bs).length = bs.length ∨
    ((place c x bs).length = bs.length+1 ∧ ∀ b ∈ bs, c < x+b.sum) := by
  induction bs with
  | nil => simp [place]
  | cons b bs ih =>
    rw [place]
    split
    · simp
    · simp only [List.length_cons,List.forall_mem_cons]
      grind

def price (c x : ℕ) := if c < 2*x then 2 else if c < 3*x then 1 else 0

theorem per_bin (c : ℕ) (b : List ℕ) (ok : b.sum ≤ c) :
    (b.map (price c)).sum ≤ 3 := by
  suffices h : ((b.map (price c)).sum = 0 ∨ c < 3*b.sum) ∧
      ((b.map (price c)).sum ≤ 1 ∨ c < 2*b.sum) ∧
      ((b.map (price c)).sum ≤ 2 ∨ 5*c < 6*b.sum) ∧
      (b.map (price c)).sum ≤ 3 from h.2.2.2
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons,List.map_cons] at *
    specialize ih (by omega)
    unfold price at *
    split <;> try split
    all_goals omega

theorem lower (c : ℕ) (bs : Packing) (v : Valid c bs) :
    bs.flatten.sum ≤ c*bs.length ∧ (bs.flatten.map (price c)).sum ≤ 3*bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have e := (v b (by simp)).1
    have h := per_bin c b e
    specialize ih (fun y hy => v y (by simp [hy]))
    simp only [List.flatten_cons,List.sum_append,List.map_append,List.length_cons,Nat.mul_succ]
    omega

theorem crowded (c x : ℕ) (bs : Packing) (big : c < 3*x)
    (v : Valid c bs) (heavy : ∀ y ∈ bs.flatten, x ≤ y)
    (full : ∀ b ∈ bs, c < x+b.sum) :
    2*bs.length ≤ (bs.flatten.map (price c)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatten_cons,List.mem_append] at heavy
    have gt := full b (by simp)
    have ne := (v b (by simp)).2
    specialize ih (fun y hy => v y (by simp [hy])) (fun y hy => heavy y (.inr hy))
      (fun y hy => full y (by simp [hy]))
    have paid : 2 ≤ (b.map (price c)).sum := by
      cases b with
      | nil => contradiction
      | cons y ys =>
        have z := heavy y (.inl (by simp))
        cases ys with
        | nil => simp [price] at *; split <;> omega
        | cons w ws =>
          have t := heavy w (.inl (by simp))
          simp only [List.map_cons,List.sum_cons,price]
          split_ifs <;> omega
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons]
    omega

theorem dense (c x : ℕ) (bs : Packing) (full : ∀ b ∈ bs, c < x+b.sum) :
    (c+1-x)*bs.length ≤ bs.flatten.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have := full b (by simp)
    specialize ih (fun y hy => full y (by simp [hy]))
    rw [List.length_cons,Nat.mul_succ,List.flatten_cons,List.sum_append]
    omega


theorem bound (c m : ℕ) (xs : List ℕ) (ok : ∀ x ∈ xs, 0 < x ∧ x ≤ c)
    (sorted : List.Pairwise (· ≤ ·) xs)
    (mass : xs.sum ≤ c*m) (w : (xs.map (price c)).sum ≤ 3*m) :
    2*(pack c xs).length ≤ 3*m+1 := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := ok x (by simp)
    have h := fun y (hy : y ∈ xs) => ok y (by simp [hy])
    obtain ⟨large,ord⟩ := List.pairwise_cons.mp sorted
    simp only [List.sum_cons,List.map_cons] at mass w
    rw [pack]
    rcases opens c x (pack c xs) with e|⟨e,full⟩
    · rw [e]
      exact ih h ord (by omega) (by omega)
    rw [e]
    obtain ⟨v,p⟩ := feasible c xs (fun y hy => (h y hy).2)
    by_cases big : c < 3*x
    · have paid := crowded c x _ big v (fun y hy => large y (p.mem_iff.mp hy)) full
      rw [(p.map (price c)).sum_eq] at paid
      have : 1 ≤ price c x := by unfold price; split_ifs <;> omega
      omega
    · have d := dense c x _ full
      rw [p.sum_eq] at d
      have a := Nat.mul_le_mul_right (pack c xs).length
        (show 2*c ≤ 3*(c+1-x) by omega)
      by_contra bad
      have b := Nat.mul_le_mul_left c
        (show 3*m ≤ 2*(pack c xs).length by omega)
      nlinarith

theorem approximation (c : ℕ) (xs : List ℕ) (ok : ∀ x ∈ xs, 0 < x ∧ x ≤ c)
    (sorted : List.Pairwise (· ≤ ·) xs) (other : Packing) (v : Valid c other)
    (same : other.flatten.Perm xs) :
    Valid c (pack c xs) ∧ (pack c xs).flatten.Perm xs ∧
    (pack c xs).length ≤ (3*other.length+1)/2 := by
  obtain ⟨a,b⟩ := lower c other v
  rw [same.sum_eq] at a
  rw [(same.map (price c)).sum_eq] at b
  have q := bound c other.length xs ok sorted a b
  obtain ⟨e,p⟩ := feasible c xs (fun y hy => (ok y hy).2)
  exact ⟨e,p,by omega⟩

end AlgorithmAnalysis.FirstFit
