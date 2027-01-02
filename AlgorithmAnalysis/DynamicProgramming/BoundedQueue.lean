module
public import AlgorithmAnalysis.DynamicProgramming.Bounded
public import AlgorithmAnalysis.Sequences.TrailingMin
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.BigOperators

/-!
# Bounded knapsack by residue classes

Along the capacities of a fixed residue, subtracting a linear profit
turns the transition into a sliding minimum. Each deque sees an initial
segment before it reaches the multiplicity limit. Zero weight allows
every copy to be taken at each capacity.
-/

@[expose] public section
namespace AlgorithmAnalysis.BoundedQueue
open Bounded Finset

inductive Event where | cell | test | copy
  deriving DecidableEq, Repr

/-- Number of capacities in a nonempty residue class. -/
def length (c w r : ℕ) := (c-r)/w+1

theorem residue_lt {c t w : ℕ} (h : t ≤ c) (hw : 0 < w) : t%w < min w (c+1) :=
  lt_min (Nat.mod_lt t hw) (by have := Nat.mod_le t w; omega)

theorem within {c t w : ℕ} (h : t ≤ c) (hw : 0 < w) : t/w < length c w (t%w) := by
  rw [length,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hw]
  have := Nat.mod_add_div' t w
  omega

abbrev Classes (c w : ℕ) := Σ r : Fin (min w (c+1)), Fin (length c w r)

def coordinates (c w : ℕ) (hw : 0 < w) :
    Classes c w ≃ Fin (c+1) where
  toFun (t : Classes c w) := ⟨t.1.val+t.2.val*w,by
        have a := t.1.isLt
        have b : t.2.val*w ≤ c-t.1.val :=
          (Nat.le_div_iff_mul_le hw).mp (Nat.le_of_lt_succ t.2.isLt)
        omega⟩
  invFun t := ⟨⟨t.val%w,residue_lt (Nat.le_of_lt_succ t.isLt) hw⟩,
    ⟨t.val/w,within (Nat.le_of_lt_succ t.isLt) hw⟩⟩
  left_inv := by
    rintro ⟨r,i⟩
    have b : r.val < w := lt_of_lt_of_le r.isLt (min_le_left _ _)
    apply Sigma.ext
    · exact Fin.ext ((Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt b))
    · refine (Fin.heq_ext_iff ?_).mpr ?_
      · simp [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]
      · simp [Nat.add_mul_div_right _ _ hw,Nat.div_eq_of_lt b]
  right_inv := fun t => Fin.ext (Nat.mod_add_div' _ _)

theorem sum_length (c w : ℕ) (hw : 0 < w) :
    (∑ r : Fin (min w (c+1)), length c w r) = c+1 := by
  simpa [Classes] using Fintype.card_congr (coordinates c w hw)

def offset (a : Item) (p : ℕ → ℕ) (r j : ℕ) : ℤ :=
  ↑(j*a.profit) - ↑(p (r+j*a.weight))

def chain (a : Item) (p : ℕ → ℕ) (c r : ℕ) :=
  (TrailingMin.minima a.limit
    ((List.range (length c a.weight r)).map (offset a p r))).map List.toArray

def read (a : Item) (q : Array (Option ℤ)) (i : ℕ) :=
  ((↑(i*a.profit) : ℤ) - q[i]?.join.getD 0).toNat

theorem window_iff (f : ℕ → ℤ) {n i : ℕ} (hi : i < n) (k : ℕ) (z : ℤ) :
    z ∈ ((((List.range n).map f).take (i+1)).drop (i-k)) ↔
    ∃ j, i-k ≤ j ∧ j ≤ i ∧ f j = z := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨d,b⟩
    rw [List.getElem?_drop,List.getElem?_take] at b
    split at b
    · rw [List.getElem?_map,List.getElem?_range (by omega),Option.map_some,Option.some.injEq] at b
      exact ⟨i-k+d,by omega,by omega,b⟩
    · cases b
  · rintro ⟨j,b,h,rfl⟩
    refine ⟨j-(i-k),?_⟩
    rw [List.getElem?_drop,Nat.add_sub_of_le b,List.getElem?_take,ite_eq_left (by omega),
      List.getElem?_map,List.getElem?_range (h.trans_lt hi),Option.map_some]

structure Best (a : Item) (p : ℕ → ℕ) (t v : ℕ) : Prop where
  realize : ∃ k ≤ a.limit, k*a.weight ≤ t ∧ v = k*a.profit+p (t-k*a.weight)
  bound : ∀ k ≤ a.limit, k*a.weight ≤ t → k*a.profit+p (t-k*a.weight) ≤ v

theorem gain_eq (a : Item) (p : ℕ → ℕ) {t i r j : ℕ} (e : t = r+i*a.weight)
    (h : j ≤ i) :
    (↑(i*a.profit) : ℤ) - offset a p r j =
      ↑((i-j)*a.profit+p (t-(i-j)*a.weight)) := by
  have split (w : ℕ) : (i-j)*w+j*w=i*w := by rw [← Nat.add_mul,Nat.sub_add_cancel h]
  have hw := split a.weight
  have hp := split a.profit
  rw [show t-(i-j)*a.weight = r+j*a.weight by omega,offset]
  omega

theorem read_spec (a : Item) (p : ℕ → ℕ) (c : ℕ) (hw : 0 < a.weight)
    {t : ℕ} (ht : t ≤ c) :
    Best a p t (read a (chain a p c (t%a.weight)).value (t/a.weight)) := by
  let i := t/a.weight
  let r := t%a.weight
  have e : t = r+i*a.weight := (Nat.mod_add_div' _ _).symm
  have b : i < length c a.weight r := within ht hw
  let xs := (List.range (length c a.weight r)).map (offset a p r)
  let win := (xs.take (i+1)).drop (i-a.limit)
  have mem (z : ℤ) : z ∈ win ↔ ∃ j, i-a.limit ≤ j ∧ j ≤ i ∧ offset a p r j = z :=
    window_iff _ b _ _
  have here := (mem _).mpr ⟨i,Nat.sub_le _ _,le_rfl,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m, win.min? = some m := by
    cases l : win.min? with
    | none => rw [List.min?_eq_none_iff.mp l] at here; cases here
    | some m => exact ⟨_,rfl⟩
  obtain ⟨occ,least⟩ := List.min?_eq_some_iff.mp hm
  have low := (TrailingMin.minima_spec a.limit xs).2.1 i (by simpa [xs] using b)
  have get : (chain a p c r).value[i]? = some (some m) := by
    rw [chain,Joint.map,List.getElem?_toArray]
    exact low.trans (congrArg some hm)
  change Best a p t (read a (chain a p c r).value i)
  rw [read,get,Option.join_some,Option.getD_some]
  constructor
  · obtain ⟨j,l,h,rfl⟩ := (mem _).mp occ
    refine ⟨i-j,by omega,?_,?_⟩
    · have := Nat.mul_le_mul_right a.weight (Nat.sub_le i j)
      omega
    · rw [gain_eq a p e h,Int.toNat_natCast]
  · intro k hk cap
    have b' : k ≤ i := (Nat.le_div_iff_mul_le hw).mpr cap
    have sm := least _ ((mem _).mpr ⟨i-k,by omega,Nat.sub_le _ _,rfl⟩)
    have eq := gain_eq a p e (Nat.sub_le i k)
    rw [Nat.sub_sub_self b'] at eq
    omega

def prepare (a : Item) (p : ℕ → ℕ) (c : ℕ) : Joint Event (ℕ → ℕ) :=
  if hw : 0 < a.weight then
    let rows := cache (fun r : Fin (min a.weight (c+1)) => chain a p c r)
    ⟨fun t => if h : t ≤ c then
        read a (rows ⟨t%a.weight,residue_lt h hw⟩).value (t/a.weight)
      else 0,
      fun
        | .cell => 0
        | .test => ∑ r, (rows r).cost .test
        | .copy => ∑ r, (rows r).cost .copy⟩
  else .pure (fun t => a.limit*a.profit+p t)

theorem prepare_spec (a : Item) (p : ℕ → ℕ) (c : ℕ) :
    let z := prepare a p c
    z.cost .cell = 0 ∧ z.cost .test ≤ 2*(c+1) ∧ z.cost .copy ≤ c+1 ∧
      ∀ t ≤ c, Best a p t (z.value t) := by
  dsimp only [prepare]
  split
  next hw =>
    dsimp only
    refine ⟨rfl,?_,?_,?_⟩
    · conv => rhs; rw [← sum_length c a.weight hw,Finset.mul_sum]
      apply sum_le_sum
      intro r _
      rw [cache_at]
      have h := (TrailingMin.minima_spec a.limit
        ((List.range (length c a.weight r)).map (offset a p r))).2.2.1
      apply h.trans
      rw [List.length_map,List.length_range,MonotoneWindow.limit]
      split
      · exact Nat.zero_le _
      · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · conv => rhs; rw [← sum_length c a.weight hw]
      apply sum_le_sum
      intro r _
      rw [cache_at]
      have h := (TrailingMin.minima_spec a.limit
        ((List.range (length c a.weight r)).map (offset a p r))).2.2.2
      apply h.trans
      rw [List.length_map,List.length_range]
      exact Nat.sub_le _ _
    · intro t ht
      rw [dite_eq_left ht,cache_at]
      exact read_spec _ _ _ hw ht
  next hw =>
    have z : a.weight = 0 := by omega
    refine ⟨rfl,Nat.zero_le _,Nat.zero_le _,?_⟩
    intro t _
    constructor
    · exact ⟨a.limit,le_rfl,by simp [z],by simp [z,Joint.pure]⟩
    · intro k hk _
      simpa [z,Joint.pure] using Nat.mul_le_mul_right a.profit hk

def row (c : ℕ) (f : ℕ → ℕ) : Joint Event (ℕ → ℕ) :=
  (Joint.atEvent .cell (Measured.materialize Unit (fun t : Fin (c+1) => f t))).map
    (fun v t => v ⟨min t c,by omega⟩)

theorem row_spec (c : ℕ) (f : ℕ → ℕ) :
    let z := row c f
    z.cost .cell = c+1 ∧ z.cost .test = 0 ∧ z.cost .copy = 0 ∧
      ∀ t ≤ c, z.value t = f t := by
  simp [row,Joint.map,Joint.atEvent,Measured.materialize_exact]
  intro t h
  rw [min_eq_left h]

def Optimal (xs : List Item) (t v : ℕ) :=
  (∃ w ≤ t, Feasible xs w v) ∧ ∀ w u, Feasible xs w u → w ≤ t → u ≤ v

theorem Best.optimal {a : Item} {xs : List Item} {t v : ℕ} {p : ℕ → ℕ}
    (best : Best a p t v) (prev : ∀ s ≤ t, Optimal xs s (p s)) :
    Optimal (a::xs) t v := by
  constructor
  · obtain ⟨k,h,b,rfl⟩ := best.realize
    obtain ⟨w,small,ok⟩ := (prev (t-k*a.weight) (Nat.sub_le _ _)).1
    exact ⟨k*a.weight+w,by omega,.add h ok⟩
  · intro w u h limit
    cases h with
    | @add _ _ i wt pr copies rest =>
      have b := (prev (t-i*a.weight) (Nat.sub_le _ _)).2 wt pr rest (by omega)
      exact (Nat.add_le_add_left b _).trans (best.bound i copies (by omega))

def table (c : ℕ) : List Item → Joint Event (ℕ → ℕ)
  | [] => .pure (fun _ => 0)
  | a::xs => (table c xs).bind fun p => (prepare a p c).bind (row c)

theorem table_spec (c : ℕ) (xs : List Item) :
    let z := table c xs
    z.cost .cell = xs.length*(c+1) ∧ z.cost .test ≤ 2*z.cost .cell ∧
      z.cost .copy ≤ z.cost .cell ∧ ∀ t ≤ c, Optimal xs t (z.value t) := by
  induction xs with
  | nil =>
    refine ⟨by simp [table,Joint.pure],le_rfl,le_rfl,?_⟩
    intro t _
    refine ⟨⟨0,Nat.zero_le _,.none⟩,?_⟩
    intro w u h _
    cases h
    exact le_rfl
  | cons a xs ih =>
    obtain ⟨b,d,u,prev⟩ := ih
    obtain ⟨cells,tests,copies,opt⟩ := prepare_spec a (table c xs).value c
    obtain ⟨l,m,n,e⟩ := row_spec c (prepare a (table c xs).value c).value
    simp only [table,Joint.bind,Pi.add_apply,List.length_cons,Nat.succ_mul]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro t h
    rw [e t h]
    exact (opt t h).optimal (fun s le => prev s (le.trans h))

def solve (xs : List Item) (c : ℕ) := (table c xs).map (· c)

theorem solve_spec (xs : List Item) (c : ℕ) :
    let z := solve xs c
    z.cost .cell = xs.length*(c+1) ∧ z.cost .test ≤ 2*z.cost .cell ∧
      z.cost .copy ≤ z.cost .cell ∧ Optimal xs c z.value := by
  obtain ⟨b,d,u,prev⟩ := table_spec c xs
  exact ⟨b,d,u,prev c le_rfl⟩

theorem agrees (xs : List Item) (c : ℕ) :
    (solve xs c).value = (Bounded.solve xs c).value := by
  obtain ⟨⟨w,b,h⟩,max⟩ := (solve_spec xs c).2.2.2
  obtain ⟨_,⟨w',b',h'⟩,max'⟩ := Bounded.solve_spec xs c
  exact Nat.le_antisymm (max' _ _ h b) (max _ _ h' b')

end AlgorithmAnalysis.BoundedQueue
