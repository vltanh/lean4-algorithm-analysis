module
public import AlgorithmAnalysis.DataStructures.Fenwick

/-! Tensoring the odd-cell Fenwick layout. The outer level combines rows,
and every materialized cell of that level is an ordinary Fenwick tree.
The write unit is a logical integer cell, independent of array copying. -/
@[expose] public section
namespace AlgorithmAnalysis.FenwickGrid
open Finset Measured RankCarry Fenwick

abbrev Grid := ℕ → ℕ → ℤ
def pairRows (x : Grid) (i j : ℕ) := x (2*i) j + x (2*i+1) j
def change (x : Grid) (i j : ℕ) (d : ℤ) (a : ℕ) :=
  if i=a then RangeSums.bump (x a) j d else x a

inductive Rows
  | empty
  | level (odd : Array Tree) (even : Rows)

def read (a : Array Tree) (i : ℕ) := a[i]?.getD Tree.empty

inductive Valid (w : ℕ) : Rows → ℕ → Grid → Prop
  | empty (x) : Valid w .empty 0 x
  | level {h : ℕ} {odd : Array Tree} {even : Rows} {x : Grid}
      (pos : 0 < h) (size : odd.size = (h+1)/2)
      (row : ∀ i < odd.size, Represents (read odd i) w (x (2*i)))
      (rest : Valid w even (h/2) (pairRows x)) : Valid w (.level odd even) h x

def blank (w h : ℕ) : Rows :=
  if h=0 then .empty else
    .level (Array.replicate ((h+1)/2) (buildFrom w (fun _ => 0)).value) (blank w (h/2))
termination_by h
decreasing_by omega

theorem blank_spec (w h : ℕ) : Valid w (blank w h) h (fun _ _ => 0) := by
  rw [blank]
  split
  · subst h; exact .empty _
  · refine .level (by omega) (by simp) ?_ ?_
    · intro i hi
      simp only [Array.size_replicate] at hi
      simpa [read,hi] using (buildFrom_spec w (fun _ => 0)).1
    · simpa [show pairRows (fun _ _ => 0) = fun _ _ => 0 by funext a b; simp [pairRows]]
        using blank_spec w (h/2)
termination_by h
decreasing_by omega

def strip (l r : ℕ) : Rows → ℕ → Measured Read ℤ
  | .empty,_ => .pure 0
  | .level a t,k =>
    let z := strip l r t (k/2)
    if k%2=0 then z else
      z.bind fun s => (Fenwick.query (read a (k/2)) l r).map (s+·)

def rowSums (l r : ℕ) (x : Grid) (a : ℕ) := ∑ j ∈ Ico l r, x a j

theorem pair_sum (x : Grid) (l r : ℕ) :
    rowSums l r (pairRows x) = pairs (rowSums l r x) := by
  funext a
  simp [rowSums,pairs,pairRows,sum_add_distrib]

variable {w h : ℕ} {t : Rows} {x : Grid}

theorem Valid.strip_spec (ok : Valid w t h x) {l r k : ℕ}
    (lr : l ≤ r) (rw : r ≤ w) (kh : k ≤ h) :
    (strip l r t k).value = ∑ i ∈ range k, rowSums l r x i ∧
    (strip l r t k).cost = pop k * (pop l + pop r) := by
  induction ok generalizing k with
  | empty =>
    have : k=0 := by omega
    simp [this,strip,Measured.pure]
  | @level h a t x pos size row _ ih =>
    obtain ⟨v,c⟩ := ih (show k/2 ≤ h/2 by omega)
    rw [pair_sum,sum_pairs] at v
    rw [strip]
    split
    next e =>
      have p : pop k = pop (k/2) := by
        by_cases z : k=0
        · simp [z]
        rw [pop_step z,e,Nat.add_zero]
      exact ⟨v.trans (by rw [show 2*(k/2)=k by omega]),by rw [c,← p]⟩
    next e =>
      obtain ⟨u,b,_⟩ := (row (k/2) (by omega)).query_spec lr rw
      simp only [Measured.bind,Measured.map,v,c,u,b]
      constructor
      · conv => rhs; rw [show k=2*(k/2)+1 by omega,sum_range_succ]
        rfl
      · rw [pop_step (show k ≠ 0 by omega),show k%2 = 1 by omega,Nat.succ_mul]

def rectangle (t : Rows) (a b l r : ℕ) :=
  (strip l r t b).bind fun top => (strip l r t a).map (top-·)

theorem Valid.rectangle_spec (ok : Valid w t h x) {a b l r : ℕ}
    (ab : a ≤ b) (bh : b ≤ h) (lr : l ≤ r) (rw : r ≤ w) :
    (rectangle t a b l r).value = ∑ i ∈ Ico a b, ∑ j ∈ Ico l r, x i j ∧
    (rectangle t a b l r).cost = (pop a+pop b)*(pop l+pop r) := by
  obtain ⟨u,c⟩ := ok.strip_spec lr rw bh
  obtain ⟨v,d⟩ := ok.strip_spec lr rw (ab.trans bh)
  simp only [rectangle,Measured.bind,Measured.map,u,c,v,d,sum_Ico_eq_sub _ ab,
    rowSums,Nat.add_mul]
  exact ⟨trivial,Nat.add_comm _ _⟩

def update (j : ℕ) (d : ℤ) : Rows → ℕ → Measured Write Rows
  | .empty,_ => .pure .empty
  | .level a t,i =>
    let z := update j d t (i/2)
    if i%2=0 ∧ i/2 < a.size then
      (Fenwick.add (read a (i/2)) j d).bind fun u =>
        z.map (.level (a.setIfInBounds (i/2) u))
    else z.map (.level a)

theorem pair_update (x : Grid) (i j : ℕ) (d : ℤ) :
    pairRows (change x i j d) = change (pairRows x) (i/2) j d := by
  funext a b
  simp only [pairRows,change]
  split_ifs <;> simp only [RangeSums.bump,pairRows] <;> split_ifs <;> omega

theorem Valid.update_spec (ok : Valid w t h x) (i j : ℕ) (d : ℤ) :
    let z := update j d t i
    Valid w z.value h (change x i j d) ∧ z.cost ≤ bits h * bits w ∧
    (i=0 → j=0 → z.cost = bits h * bits w) := by
  induction ok generalizing i with
  | empty => simp [update,Measured.pure,bits,Valid.empty]
  | @level h a t x pos size row _ ih =>
    obtain ⟨u,c,z⟩ := ih (i/2)
    rw [← pair_update] at u
    simp only [update,bits_step pos,Nat.succ_mul]
    split
    next e =>
      obtain ⟨v,b,q⟩ := (row (i/2) e.2).add_spec j d
      simp only [Measured.bind,Measured.map]
      refine ⟨.level pos (by simp [size]) ?_ u,by omega,?_⟩
      · intro k hk
        simp only [Array.size_setIfInBounds] at hk
        by_cases eq : i/2=k
        · rw [eq,show 2*k=i by omega,change,ite_eq_left rfl]
          rw [eq,show 2*k=i by omega] at v
          simpa [read,Array.getElem?_setIfInBounds,hk] using v
        · rw [change,ite_eq_right (show i ≠ 2*k by omega)]
          simpa [read,Array.getElem?_setIfInBounds,eq,Ne.symm eq] using row k hk
      · intro f g
        rw [q g,z (by omega) g,Nat.add_comm]
    next e =>
      simp only [Measured.map]
      refine ⟨.level pos size ?_ u,by omega,by omega⟩
      intro k hk
      rw [change,ite_eq_right (by omega)]
      exact row k hk

end AlgorithmAnalysis.FenwickGrid
