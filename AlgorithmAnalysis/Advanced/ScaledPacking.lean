module
public import AlgorithmAnalysis.DynamicProgramming.Packing
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A value-scaled 0/1 knapsack scheme. Reuse the capacity DP on the
discarded items. Its capacity is allowed lost profit, and its objective
is removed weight. -/

@[expose] public section
namespace AlgorithmAnalysis.ProfitScaling
open Packing Finset
variable {α : Type} [DecidableEq α] (w p : α → ℕ) (xs : List α) (cap : ℕ)

theorem complement (f : α → ℕ) {xs ys : List α} (h : ys.Sublist xs) :
    total f ys + total f (xs.diff ys) = total f xs := by
  simpa [total] using total_perm f (complement_perm h)

def admissible (row : Fin (total p xs+1) → Pick α) :=
  univ.filter fun j => total w xs ≤ cap + (row j).gain

def invert :=
  (table p w (total p xs) xs).map fun row =>
    let a := admissible w p xs cap row
    if h : a.Nonempty then xs.diff (row (a.min' h)).items else []

theorem inverse_exact :
    let t := invert w p xs cap
    t.cost = xs.length*(total p xs+1) ∧ t.value.Sublist xs ∧ total w t.value ≤ cap ∧
    ∀ ys, List.Sublist ys xs → total w ys ≤ cap → total p ys ≤ total p t.value := by
  obtain ⟨cost,h⟩ := table_spec p w (total p xs) xs
  let r := (table p w (total p xs) xs).value
  let a := admissible w p xs cap r
  have eligible (ys : List α) (sub : ys.Sublist xs) (fits : total w ys ≤ cap) :
      ∃ j ∈ a, j.val = total p (xs.diff ys) := by
    have c := complement p sub
    let j : Fin (total p xs+1) := ⟨total p (xs.diff ys),by omega⟩
    have le : total w (xs.diff ys) ≤ (r j).gain :=
      (h j).2.2.2 _ (List.diff_sublist _ _) le_rfl
    have b := complement w sub
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    omega
  obtain ⟨j,hj,_⟩ := eligible [] (List.nil_sublist _) (Nat.zero_le _)
  have ne : a.Nonempty := ⟨j,hj⟩
  let k := a.min' ne
  have sel : total w xs ≤ cap + (r k).gain := (mem_filter.mp (min'_mem a ne)).2
  have e : (invert w p xs cap).value = xs.diff (r k).items := by
    simp only [invert,Measured.map]
    exact dite_eq_left ne
  have spec : Best p w xs k.val (r k) := h k
  obtain ⟨sub,b,c,_⟩ := spec
  dsimp only
  rw [e]
  refine ⟨cost,List.diff_sublist _ _,?_,?_⟩
  · have := complement w sub; omega
  · intro ys hy fy
    obtain ⟨i,hi,eq⟩ := eligible ys hy fy
    have e' : k.val ≤ i.val := min'_le a _ hi
    have l := complement p sub
    have u := complement p hy
    omega

def largest (p : α → ℕ) : List α → ℕ
  | [] => 0
  | x::ys => max (p x) (largest p ys)

omit [DecidableEq α] in
theorem max_spec :
    (∀ x ∈ xs, p x ≤ largest p xs) ∧
    ∀ z, (∀ x ∈ xs, p x ≤ z) → largest p xs ≤ z := by
  induction xs with
  | nil => simp [largest]
  | cons x xs ih =>
    simp only [List.forall_mem_cons,largest]
    exact ⟨⟨le_max_left _ _,fun y hy => le_max_of_le_right (ih.1 y hy)⟩,
      fun z b => max_le b.1 (ih.2 _ b.2)⟩

def scale (m factor : ℕ) (x : α) := p x * factor / m

omit [DecidableEq α] in
theorem rounding (m factor : ℕ) (bounded : ∀ x ∈ xs, p x ≤ m) :
    let v := scale p m factor
    total v xs ≤ xs.length*factor ∧
    total v xs*m ≤ total p xs*factor ∧
    total p xs*factor ≤ total v xs*m + xs.length*m := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨h,b⟩ := List.forall_mem_cons.mp bounded
    obtain ⟨a,l,u⟩ := ih b
    have r : scale p m factor x ≤ factor :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right factor h)
    have s : scale p m factor x*m ≤ p x*factor := Nat.div_mul_le_self _ _
    have t : p x*factor ≤ scale p m factor x*m + m := by
      by_cases z : m = 0
      · have e : p x = 0 := by omega
        simp [z,e]
      · exact (Nat.lt_div_mul_add (Nat.pos_of_ne_zero z)).le
    simp only [total_cons,List.length_cons,add_mul,one_mul]
    omega

def solve (d : ℕ) := invert w (scale p (largest p xs) (xs.length*d)) xs cap

/-- Preprocess by dropping individually infeasible items. For d ≥ 1
the output loses at most a 1/d fraction of optimum. -/
theorem approximation (d : ℕ) (fits : ∀ x ∈ xs, w x ≤ cap) (opt : Pick α)
    (best : Best w p xs cap opt) :
    let z := solve w p xs cap d
    z.cost ≤ xs.length * (xs.length * (xs.length*d)+1) ∧
    z.value.Sublist xs ∧ total w z.value ≤ cap ∧
    (d-1)*opt.gain ≤ d * total p z.value := by
  let m := largest p xs
  let f := xs.length*d
  let v := scale p m f
  obtain ⟨cost,sub,ok,comp⟩ := inverse_exact w v xs cap
  have bound := (max_spec p xs).1
  have mx : m ≤ opt.gain := (max_spec p xs).2 _ fun x hx => by
    have := best.2.2.2 [x] (List.singleton_sublist.mpr hx) (by simpa [total] using fits x hx)
    simpa [total] using this
  refine ⟨cost.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (rounding p xs m f bound).1 _)),sub,ok,?_⟩
  let z := (invert w v xs cap).value
  have lo := (rounding p z m f (fun x hx => bound x (sub.subset hx))).2.1
  have hi := (rounding p opt.items m f (fun x hx => bound x (best.1.subset hx))).2.2
  rw [best.2.2.1] at hi
  have a := Nat.mul_le_mul_right m (comp opt.items best.1 best.2.1)
  have b := Nat.mul_le_mul best.1.length_le mx
  have eq : opt.gain * f ≤ total p z * f + xs.length * opt.gain :=
    hi.trans (Nat.add_le_add (a.trans lo) b)
  change (d-1)*opt.gain ≤ d * total p z
  by_cases zero : xs.length = 0
  · have emp := List.length_eq_zero_iff.mp zero
    have e := best.1
    rw [emp] at e
    have val := best.2.2.1
    simp [List.sublist_nil.mp e,total] at val
    simp [← val]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
  have c : xs.length * (d*opt.gain) ≤ xs.length * (d*total p z) + xs.length * opt.gain := by
    unfold f at eq
    convert eq using 1 <;> ring
  rw [Nat.sub_mul,one_mul,Nat.mul_sub]
  omega

end AlgorithmAnalysis.ProfitScaling
