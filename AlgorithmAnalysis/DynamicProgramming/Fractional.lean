module
public import AlgorithmAnalysis.DynamicProgramming.Packing
public import AlgorithmAnalysis.Sequences.Ordering
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fractional knapsack with a capacity price

The input gives the available weight of each item and its value per
unit. Both are nonnegative rationals. A list of loads pairs every
input item with the amount taken, retaining repetitions. The marginal
price of capacity certifies optimality independently of the order.
-/

@[expose] public section
namespace AlgorithmAnalysis.Fractional
open Measured

structure Item where
  weight : ℚ
  rate : ℚ
  deriving Repr, DecidableEq

abbrev Loads := List (Item × ℚ)

structure Plan where
  loads : Loads
  price : ℚ
  deriving Repr

def Valid (xs : List Item) := ∀ x ∈ xs, 0 ≤ x.weight ∧ 0 ≤ x.rate

def used (ys : Loads) := (ys.map Prod.snd).sum
def gain (ys : Loads) := (ys.map fun (x,w) => x.rate * w).sum

def Feasible (xs : List Item) (c : ℚ) (ys : Loads) :=
  (ys.map Prod.fst).Perm xs ∧
  (∀ y ∈ ys, 0 ≤ y.2 ∧ y.2 ≤ y.1.weight) ∧ used ys ≤ c

def extra (p : ℚ) (x : Item) := max (x.rate - p) 0 * x.weight

def ceiling (xs : List Item) (c p : ℚ) := p*c + (xs.map (extra p)).sum

def Certified (xs : List Item) (c : ℚ) (a : Plan) :=
  Feasible xs c a.loads ∧ 0 ≤ a.price ∧ gain a.loads = ceiling xs c a.price

theorem per_item (x : Item) (p w : ℚ) (pos : 0 ≤ w) (fit : w ≤ x.weight) :
    x.rate*w ≤ p*w + extra p x := by
  have h := mul_le_mul (le_max_left (x.rate-p) 0) fit pos (le_max_right _ _)
  unfold extra
  linarith

theorem upper {xs : List Item} {c p : ℚ} {ys : Loads}
    (hp : 0 ≤ p) (ok : Feasible xs c ys) : gain ys ≤ ceiling xs c p := by
  have point : gain ys ≤ p * used ys + ((ys.map Prod.fst).map (extra p)).sum := by
    have bounds := ok.2.1
    clear ok
    induction ys with
    | nil => simp [gain,used]
    | cons y ys ih =>
      have pair := bounds y List.mem_cons_self
      have localBound := per_item y.1 p y.2 pair.1 pair.2
      specialize ih (fun z h => bounds z (List.mem_cons_of_mem _ h))
      simp only [gain, used, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      linarith
  rw [(ok.1.map (extra p)).sum_eq] at point
  exact point.trans (add_le_add_left (mul_le_mul_of_nonneg_left ok.2.2 hp) _)

theorem Certified.optimal {xs : List Item} {c : ℚ} {a : Plan}
    (cert : Certified xs c a) {ys : Loads} (ok : Feasible xs c ys) :
    gain ys ≤ gain a.loads := by
  rw [cert.2.2]
  exact upper cert.2.1 ok

inductive Work where | comparison | item

def scan : List Item → ℚ → Measured Work Plan
  | [], _ => Measured.pure ⟨[],0⟩
  | x :: xs, c =>
    let w := min x.weight c
    (scan xs (c - w)).bind fun a =>
      tick Work ⟨(x,w)::a.loads, if c ≤ x.weight then x.rate else a.price⟩

theorem scan_cost (xs : List Item) (c : ℚ) : (scan xs c).cost = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [scan, Measured.bind, ih]

theorem scan_zero {xs : List Item} (ok : Valid xs) :
    gain (scan xs 0).value.loads = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := min_eq_right (ok x List.mem_cons_self).1
    specialize ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    simp [scan, Measured.bind, tick, h, gain] at ih ⊢
    exact ih

def Sorted (xs : List Item) := xs.Pairwise (fun x y => y.rate ≤ x.rate)

theorem price_bound {xs : List Item} {b : ℚ} (pos : 0 ≤ b)
    (limit : ∀ x ∈ xs, x.rate ≤ b) (c : ℚ) : (scan xs c).value.price ≤ b := by
  induction xs generalizing c with
  | nil => exact pos
  | cons x xs ih =>
    simp only [scan, Measured.bind, tick]
    split
    · exact limit x List.mem_cons_self
    exact ih (fun y h => limit y (List.mem_cons_of_mem _ h)) _

theorem scan_spec {xs : List Item} {c : ℚ} (valid : Valid xs)
    (sorted : Sorted xs) (pos : 0 ≤ c) : Certified xs c (scan xs c).value := by
  induction xs generalizing c with
  | nil =>
    simp [scan, Measured.pure, Certified, Feasible, used, gain, ceiling, pos]
  | cons x xs ih =>
    obtain ⟨weight,rate⟩ := valid x List.mem_cons_self
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    have rest : Valid xs := fun y hy => valid y (List.mem_cons_of_mem _ hy)
    let w := min x.weight c
    let a := (scan xs (c-w)).value
    have p : 0 ≤ c - w := sub_nonneg.mpr (min_le_right _ _)
    have h : Certified xs (c-w) a := ih rest tail p
    have price : a.price ≤ x.rate := price_bound rate first _
    change Certified _ _ ⟨(x,w) :: a.loads, if c ≤ x.weight then x.rate else a.price⟩
    refine ⟨⟨h.1.1.cons _,?_,?_⟩,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|m
      · exact ⟨le_min weight pos, min_le_left _ _⟩
      exact h.1.2.1 _ m
    · change w + used a.loads ≤ c
      exact add_le_of_le_sub_left h.1.2.2
    · split
      · exact rate
      exact h.2.1
    change x.rate*w + gain a.loads =
      ceiling (x::xs) c (if c ≤ x.weight then x.rate else a.price)
    split
    · next partialFill =>
      have noMore : gain a.loads = 0 := by
        simpa [a,w,min_eq_right partialFill] using scan_zero rest
      have empty : (xs.map (extra x.rate)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        simp [extra,max_eq_right (sub_nonpos.mpr (first y hy))]
      simp [ceiling, w, min_eq_right partialFill, noMore, empty, extra]
    · next fits =>
      have wEq : w = x.weight := min_eq_left (le_of_not_ge fits)
      rw [h.2.2]
      simp only [ceiling, List.map_cons, List.sum_cons, wEq]
      rw [extra, max_eq_left (sub_nonneg.mpr price)]
      ring

abbrev Key := ℚ ×ₗ ℚ
def encode (x : Item) : Key := toLex (-x.rate,x.weight)
def decode (x : Key) : Item := ⟨(ofLex x).2,-(ofLex x).1⟩

@[simp] theorem decode_encode (x : Item) : decode (encode x) = x := by
  simp [encode,decode]

def order (xs : List Item) :=
  (Ordering.mergeSort (xs.map encode)).map (List.map decode)

theorem order_spec (xs : List Item) :
    (order xs).value.Perm xs ∧ Sorted (order xs).value ∧
    (order xs).cost + 2 ^ Nat.clog 2 xs.length ≤ xs.length * Nat.clog 2 xs.length + 1 := by
  obtain ⟨_,perm,s⟩ := Ordering.mergeSort_spec (xs.map encode)
  refine ⟨?_,?_,?_⟩
  · simpa [order,Measured.map,List.map_map,Function.comp_def] using perm.map decode
  · apply List.pairwise_map.mpr
    apply s.imp
    intro a b h
    exact neg_le_neg (Prod.Lex.le_iff'.mp h).1
  simpa [order, Measured.map] using Ordering.mergeSort_comparisons (xs.map encode)

def solve (xs : List Item) (c : ℚ) :=
  ((order xs).reprice Work 1).bind fun ys => scan ys c

theorem solve_spec {xs : List Item} {c : ℚ} (valid : Valid xs) (pos : 0 ≤ c) :
    let z := solve xs c
    Certified xs c z.value ∧
    z.cost + 2 ^ Nat.clog 2 xs.length ≤ xs.length * Nat.clog 2 xs.length + 1 + xs.length := by
  obtain ⟨p,s,h⟩ := order_spec xs
  have ok := scan_spec (fun a ha => valid a (p.subset ha)) s pos
  refine ⟨⟨⟨ok.1.1.trans p,ok.1.2⟩,ok.2.1,?_⟩,?_⟩
  · simp only [solve,reprice,Measured.bind,ok.2.2,ceiling]
    rw [(p.map _).sum_eq]
  simp only [solve,reprice,Measured.bind,Nat.one_mul,scan_cost,p.length_eq]
  omega

/-- Integral items of positive weight can be relaxed to divisible quantities. -/
def item {α : Type} (w p : α → ℕ) (x : α) : Item :=
  ⟨w x, (p x : ℚ) / w x⟩

variable {α : Type} {w p : α → ℕ} {xs : List α}

theorem items_valid (w p : α → ℕ) (xs : List α) : Valid (xs.map (item w p)) := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨Nat.cast_nonneg _,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

def whole (w p : α → ℕ) (xs : List α) : Loads :=
  xs.map fun x => (item w p x, (w x : ℚ))

theorem whole_fits (p : α → ℕ) {c : ℕ} (fit : Packing.total w xs ≤ c) :
    Feasible (xs.map (item w p)) c (whole w p xs) := by
  refine ⟨?_,?_,?_⟩
  · simp [whole,Function.comp_def]
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.cast_nonneg _, le_rfl⟩
  have h : ((Packing.total w xs : ℕ) : ℚ) ≤ (c : ℚ) := Nat.cast_le.mpr fit
  simpa [Packing.total,Nat.cast_list_sum,used,whole,Function.comp_def] using h

theorem whole_gain (positive : ∀ x ∈ xs, 0 < w x) (p : α → ℕ) :
    gain (whole w p xs) = Packing.total p xs := by
  simp only [gain,whole,Packing.total,Nat.cast_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (positive x hx).ne')

theorem bounds_sublist {ys : List α} {c : ℕ} (a : Plan)
    (cert : Certified (xs.map (item w p)) c a) (positive : ∀ x ∈ xs, 0 < w x)
    (sub : ys.Sublist xs) (fit : Packing.total w ys ≤ c) :
    (Packing.total p ys : ℚ) ≤ gain a.loads := by
  have integral := upper cert.2.1 (whole_fits p fit)
  rw [whole_gain (fun x hx => positive x (sub.subset hx))] at integral
  rw [cert.2.2]
  refine integral.trans (add_le_add_right ?_ _)
  apply ((sub.map (item w p)).map (extra a.price)).sum_le_sum
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (le_max_right _ _) (items_valid w p xs x hx).1

theorem bounds_pack (positive : ∀ x ∈ xs, 0 < w x) (p : α → ℕ) (c : ℕ) :
    ((Packing.pack w p c xs).value.gain : ℚ) ≤
      gain (solve (xs.map (item w p)) c).value.loads := by
  obtain ⟨_,sub,fit,eq,_⟩ := Packing.pack_spec w p c xs
  have cert := (solve_spec (items_valid w p xs) (Nat.cast_nonneg c)).1
  rw [← eq]
  exact bounds_sublist _ cert positive sub fit

end AlgorithmAnalysis.Fractional
