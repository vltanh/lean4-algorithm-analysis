module
public import AlgorithmAnalysis.DataStructures.Fenwick
public import Mathlib.Order.Basic

/-!
# Divide and conquer for monotone row minima

Each midpoint restricts the column intervals of its children. The
intervals share their pivot, so the differences of the endpoints add.
A decreasing row repeated throughout the matrix attains the read bound.
-/

@[expose] public section
namespace AlgorithmAnalysis.MonotoneRows
open Fenwick

inductive Probe where | entry

variable {α : Type} [LinearOrder α]
abbrev Matrix (α : Type) := ℕ → ℕ → α

/-- The result stores the first minimizing index and its value. -/
structure First (f : ℕ → α) (lo hi : ℕ) (z : ℕ × α) : Prop where
  left : lo ≤ z.1
  right : z.1 ≤ hi
  value : z.2 = f z.1
  least : ∀ j, lo ≤ j → j ≤ hi → z.2 ≤ f j
  first : ∀ j, lo ≤ j → j ≤ hi → f j ≤ z.2 → z.1 ≤ j

variable {f : ℕ → α} {p q : ℕ × α} {l h u v : ℕ}

theorem First.unique (a : First f l h p) (b : First f l h q) : p = q := by
  have e : p.2 = q.2 := le_antisymm ((a.least _ b.left b.right).trans_eq b.value.symm)
    ((b.least _ a.left a.right).trans_eq a.value.symm)
  exact Prod.ext (Nat.le_antisymm (a.first _ b.left b.right (b.value.symm.trans e.symm).le)
    (b.first _ a.left a.right (a.value.symm.trans e).le)) e

theorem First.restrict (a : First f l h p) (lu : l ≤ u) (up : u ≤ p.1)
    (pv : p.1 ≤ v) (vh : v ≤ h) : First f u v p :=
  ⟨up,pv,a.value,fun j x y => a.least j (lu.trans x) (y.trans vh),
    fun j x y => a.first j (lu.trans x) (y.trans vh)⟩

theorem First.congr {g : ℕ → α} (a : First f l h p)
    (eq : ∀ j, l ≤ j → j ≤ h → f j = g j) : First g l h p :=
  ⟨a.left,a.right,a.value.trans (eq _ a.left a.right),
    fun j x y => (a.least j x y).trans_eq (eq j x y),
    fun j x y e => a.first j x y ((eq j x y).trans_le e)⟩

def scan (f : ℕ → α) (lo : ℕ) : ℕ → Measured Probe (ℕ × α)
  | 0 => .tick _ (lo,f lo)
  | k+1 =>
    let z := scan f (lo+1) k
    let a := f lo
    ⟨if a ≤ z.value.2 then (lo,a) else z.value, z.cost+1⟩

theorem scan_spec (f : ℕ → α) (lo n : ℕ) :
    First f lo (lo+n) (scan f lo n).value ∧ (scan f lo n).cost = n+1 := by
  induction n generalizing lo with
  | zero =>
    refine ⟨⟨le_rfl,le_rfl,rfl,?_,?_⟩,rfl⟩
    · intro j a b
      obtain rfl : j = lo := by omega
      exact le_rfl
    · intro j a _ _
      exact a
  | succ k ih =>
    obtain ⟨old,cost⟩ := ih (lo+1)
    rw [show lo+1+k = lo+(k+1) by omega] at old
    simp only [scan,cost,and_true]
    split
    next le =>
      refine ⟨le_rfl,by simp,rfl,?_,fun j a _ _ => a⟩
      intro j a b
      by_cases same : j = lo
      · subst j; exact le_rfl
      exact le.trans (old.least j (by omega) b)
    next gt =>
      refine ⟨Nat.le_of_succ_le old.left,old.right,old.value,?_,?_⟩
      · intro j a b
        by_cases same : j = lo
        · subst j; exact le_of_not_ge gt
        exact old.least j (by omega) b
      · intro j a b d
        have ne : j ≠ lo := fun e => gt (e ▸ d)
        exact old.first j (by omega) b d

def argmin (f : ℕ → α) (lo hi : ℕ) := scan f lo (hi-lo)

theorem argmin_spec (f : ℕ → α) (bounds : l ≤ h) :
    First f l h (argmin f l h).value ∧ (argmin f l h).cost = h-l+1 := by
  simpa [argmin,Nat.add_sub_of_le bounds] using scan_spec f l (h-l)

def best (a : Matrix α) (m i : ℕ) := (argmin (a i) 0 m).value

theorem best_spec (a : Matrix α) (m i : ℕ) : First (a i) 0 m (best a m i) :=
  (argmin_spec _ (Nat.zero_le _)).1

/-- Rows are numbered from zero and the last available column is m. -/
def Ordered (a : Matrix α) (n m : ℕ) :=
  ∀ i j, i ≤ j → j < n → (best a m i).1 ≤ (best a m j).1

theorem ordered_of_crossing (a : Matrix α) (n m : ℕ)
    (cross : ∀ i j, i ≤ j → j < n → ∀ p q, p < q → q ≤ m →
      a i q < a i p → a j q < a j p) : Ordered a n m := by
  intro i j ij jn
  have left := best_spec a m i
  have right := best_spec a m j
  by_contra! rev
  have lt : a i (best a m i).1 < a i (best a m j).1 := by
    rw [← left.value]
    exact lt_of_not_ge (fun bad =>
      (Nat.not_le.mpr rev) (left.first _ right.left right.right bad))
  have below := cross i j ij jn _ _ rev left.right lt
  rw [← right.value] at below
  exact (not_lt_of_ge (right.least _ left.left left.right)) below

def divide (a : Matrix α) (s n l h : ℕ) : Measured Probe (List (ℕ × α)) :=
  if _h : n = 0 then .pure [] else
    let mid := s+n/2
    let t := argmin (a mid) l h
    let left := divide a s (n/2) l t.value.1
    let right := divide a (mid+1) (n-1-n/2) t.value.1 h
    ⟨left.value ++ t.value :: right.value, t.cost+left.cost+right.cost⟩
termination_by n
decreasing_by all_goals omega

theorem bits_mono (e : l ≤ h) : bits l ≤ bits h := by
  have le := Nat.log_mono_right (b := 2) e
  unfold bits
  split_ifs <;> omega

theorem charge {i n : ℕ} (pos : 0 < n) (a : l ≤ i) (b : i ≤ h) :
    h-l+1 + (n/2 + (i-l)*bits (n/2)) + (n-1-n/2 + (h-i)*bits (n-1-n/2)) ≤
      n + (h-l)*bits n := by
  have mono := Nat.mul_le_mul_left (h-i) (bits_mono (show n-1-n/2 ≤ n/2 by omega))
  rw [bits_step pos,Nat.mul_succ]
  have e : (h-l)*bits (n/2) = (i-l)*bits (n/2)+(h-i)*bits (n/2) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem divide_bound (a : Matrix α) (s n : ℕ) {l h : ℕ} (le : l ≤ h) :
    (divide a s n l h).cost ≤ n+(h-l)*bits n := by
  rw [divide]
  split
  · exact Nat.zero_le _
  next hn =>
    obtain ⟨p,cost⟩ := argmin_spec (a (s+n/2)) le
    have left := divide_bound a s (n/2) p.left
    have right := divide_bound a (s+n/2+1) (n-1-n/2) p.right
    exact (Nat.add_le_add (Nat.add_le_add cost.le left) right).trans
      (charge (by omega) p.left p.right)
termination_by n
decreasing_by all_goals omega

theorem divide_spec {a : Matrix α} {r m : ℕ} (ordered : Ordered a r m)
    (s n l h : ℕ) (room : s+n ≤ r) (bounds : h ≤ m)
    (inside : ∀ i, s ≤ i → i < s+n → l ≤ (best a m i).1 ∧ (best a m i).1 ≤ h) :
    (divide a s n l h).value = (List.range' s n).map (best a m) := by
  rw [divide]
  split
  next hn => simp [hn,Measured.pure]
  next hn =>
    let mid := s+n/2
    have stop : mid < s+n := by unfold mid; omega
    have lo : s ≤ mid := Nat.le_add_right _ _
    obtain ⟨left,right⟩ := inside mid lo stop
    have pick : (argmin (a mid) l h).value = best a m mid :=
      (argmin_spec _ (left.trans right)).1.unique
        ((best_spec _ _ _).restrict (Nat.zero_le _) left right bounds)
    have low := divide_spec ordered s (n/2) l (best a m mid).1 (by omega)
      (right.trans bounds) (fun i si bi =>
        ⟨(inside i si (by omega)).1,ordered i mid (by unfold mid; omega) (by omega)⟩)
    have high := divide_spec ordered (mid+1) (n-1-n/2) (best a m mid).1 h
      (by unfold mid; omega) bounds (fun i mi bi =>
        ⟨ordered mid i (by omega) (by unfold mid at *; omega),
        (inside i (by omega) (by unfold mid at *; omega)).2⟩)
    have split : List.range' s n =
        List.range' s (n/2) ++ mid :: List.range' (mid+1) (n-1-n/2) := by
      conv => lhs; arg 2; rw [show n = n/2+(n-1-n/2+1) by omega]
      rw [← List.range'_append_1,List.range'_succ]
    dsimp only
    unfold mid at pick low high
    rw [pick,low,high,split,List.map_append,List.map_cons]
termination_by n
decreasing_by all_goals omega

def solve (a : Matrix α) (n m : ℕ) := divide a 0 n 0 m

theorem solve_bound (a : Matrix α) (n m : ℕ) :
    (solve a n m).cost ≤ n+m*bits n := by
  simpa [solve] using divide_bound a 0 n (Nat.zero_le m)

theorem solve_spec {a : Matrix α} {n m : ℕ} (ordered : Ordered a n m) :
    let z := solve a n m
    z.value.length = n ∧ (∀ i < n, ∃ p, z.value[i]? = some p ∧ First (a i) 0 m p) ∧
      z.cost ≤ n+m*bits n := by
  have value := divide_spec ordered 0 n 0 m (by omega) le_rfl
    (fun i _ _ => ⟨Nat.zero_le _,(best_spec _ _ _).right⟩)
  refine ⟨by simp [solve,value],?_,solve_bound _ _ _⟩
  intro i hi
  exact ⟨_,by simp [solve,value,List.getElem?_range' hi],best_spec a m i⟩

theorem read_rows (a : Matrix α) (s n l h : ℕ) : n ≤ (divide a s n l h).cost := by
  rw [divide]
  split
  · omega
  next hn =>
    let z := argmin (a (s+n/2)) l h
    have cost : z.cost = h-l+1 := (scan_spec _ _ _).2
    have left := read_rows a s (n/2) l z.value.1
    have right := read_rows a (s+n/2+1) (n-1-n/2) z.value.1 h
    dsimp only
    unfold z at *
    omega
termination_by n
decreasing_by all_goals omega

def falling (m : ℕ) : Matrix ℕ := fun _ j => m-j

theorem high (m i : ℕ) : (argmin (falling m i) 0 m).value.1 = m := by
  have h := (argmin_spec (falling m i) (Nat.zero_le m)).1
  have e := h.least m (Nat.zero_le _) le_rfl
  rw [h.value] at e
  change m-(argmin (falling m i) 0 m).value.1 ≤ m-m at e
  exact Nat.le_antisymm h.right (by omega)

theorem full_charge (m s n : ℕ) :
    (divide (falling m) s n 0 m).cost = n+m*bits n := by
  refine Nat.le_antisymm (by simpa using divide_bound (falling m) s n (Nat.zero_le m)) ?_
  rw [divide]
  split
  next zero => simp [zero,bits]
  next hn =>
    dsimp only
    rw [high,(argmin_spec _ (Nat.zero_le m)).2,full_charge m s (n/2),
      bits_step (show 0 < n by omega),Nat.mul_succ]
    have := read_rows (falling m) (s+n/2+1) (n-1-n/2) m m
    omega
termination_by n
decreasing_by omega

theorem sharp (n m : ℕ) :
    Ordered (falling m) n m ∧ (solve (falling m) n m).cost = n+m*bits n := by
  refine ⟨?_,full_charge _ _ _⟩
  intro i j _ _
  rw [best,best,high,high]

end AlgorithmAnalysis.MonotoneRows
