module
public import AlgorithmAnalysis.Core.Tabulate
public import AlgorithmAnalysis.DynamicProgramming.MonotoneRows
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Knuth optimization for interval recurrences

An interval with endpoints i < j splits at a position k in [i,j).
Its children are the closed intervals [i,k] and [k+1,j]. Single
positions have cost zero. A charge depending on the parent interval
alone is added to the sum of the child costs.
-/

@[expose] public section
namespace AlgorithmAnalysis.KnuthTable
open MonotoneRows Finset

variable {α : Type} [AddCommMonoid α] [LinearOrder α]
abbrev Weight (α : Type) := ℕ → ℕ → α

structure Regular (w : Weight α) : Prop where
  nested : ∀ {a b c d}, a ≤ b → b ≤ c → c ≤ d → w b c ≤ w a d
  monge : ∀ {a b c d}, a ≤ b → b ≤ c → c ≤ d → w a c + w b d ≤ w a d + w b c

variable (w : Weight α)

/-- The unrestricted recurrence, with ties broken to the left. -/
def optimum (i j : ℕ) : ℕ × α :=
  if i < j then
    let f (k : ℕ) := if _h : i ≤ k ∧ k < j then
      w i j + ((optimum i k).2 + (optimum (k+1) j).2) else 0
    (argmin f i (j-1)).value
  else (i,0)
termination_by j-i
decreasing_by all_goals omega

def cost (i j : ℕ) := (optimum w i j).2
def root (i j : ℕ) := (optimum w i j).1
def score (i j k : ℕ) := w i j + (cost w i k + cost w (k+1) j)

theorem singleton (i : ℕ) : optimum w i i = (i,0) := by rw [optimum,ite_eq_right (by omega)]

theorem base (i : ℕ) : cost w i i = 0 := by rw [cost,singleton]

theorem rule {i j : ℕ} (lt : i < j) : First (score w i j) i (j-1) (optimum w i j) := by
  rw [optimum,ite_eq_left lt]
  dsimp only
  apply (argmin_spec _ (show i ≤ j-1 by omega)).1.congr
  intro k l h
  simp [score,cost,l,show k < j by omega]

theorem position {i j : ℕ} (lt : i < j) :
    i ≤ root w i j ∧ root w i j < j := by
  have h := rule w lt
  have r := h.right
  exact ⟨h.left,by unfold root; omega⟩

theorem chosen {i j : ℕ} (lt : i < j) :
    cost w i j = w i j + (cost w i (root w i j) + cost w (root w i j+1) j) :=
  (rule w lt).value

theorem trial {i j k : ℕ} (a : i ≤ k) (b : k < j) :
    cost w i j ≤ w i j + (cost w i k + cost w (k+1) j) :=
  (rule w (a.trans_lt b)).least k a (by omega)

theorem strict {i j k : ℕ} (lt : i < j) (a : i ≤ k) (b : k < root w i j) :
    cost w i j < score w i j k := by
  have u := (position w lt).2
  exact lt_of_not_ge (fun e => (Nat.not_le.mpr b) ((rule w lt).first _ a (by omega) e))

variable {w : Weight α}

section
variable [IsOrderedCancelAddMonoid α]

theorem split (ok : Regular w) (a b d : ℕ) (ab : a ≤ b) (bd : b ≤ d) :
    cost w a b + cost w b d ≤ cost w a d := by
  by_cases eq : a = d
  · have e : a = b := by omega
    subst b; subst d; simp [base]
  let r := root w a d
  have ad : a < d := by omega
  obtain ⟨lo,hi⟩ := position w ad
  change a ≤ r at lo
  change r < d at hi
  rw [chosen w ad]
  by_cases rb : r < b
  · have ih := split ok (r+1) b d rb bd
    calc
      _ ≤ (w a b + (cost w a r + cost w (r+1) b)) + cost w b d :=
        add_le_add_left (trial w lo rb) _
      _ = w a b + (cost w a r + (cost w (r+1) b + cost w b d)) := by ac_rfl
      _ ≤ _ := add_le_add (ok.nested le_rfl ab bd) (add_le_add_right ih _)
  · have br : b ≤ r := by omega
    have ih := split ok a b r ab br
    calc
      _ ≤ cost w a b + (w b d + (cost w b r + cost w (r+1) d)) :=
        add_le_add_right (trial w br hi) _
      _ = w b d + ((cost w a b + cost w b r) + cost w (r+1) d) := by ac_rfl
      _ ≤ _ := add_le_add (ok.nested ab bd le_rfl) (add_le_add_left ih _)
termination_by d-a
decreasing_by all_goals omega

theorem quadrangle (ok : Regular w) (a b j d : ℕ)
    (ab : a ≤ b) (bj : b ≤ j) (jd : j ≤ d) :
    cost w a j + cost w b d ≤ cost w a d + cost w b j := by
  by_cases eq : b = j
  · subst j; simpa [base] using split ok a b d ab jd
  let r := root w a d
  let s := root w b j
  have ad : a < d := by omega
  have ij : b < j := by omega
  obtain ⟨lo,hi⟩ := position w ad
  obtain ⟨x,y⟩ := position w ij
  change a ≤ r at lo
  change r < d at hi
  change b ≤ s at x
  change s < j at y
  have wt := ok.monge ab bj jd
  rw [chosen w ad,chosen w ij]
  by_cases rs : r ≤ s
  · have ih := quadrangle ok (r+1) (s+1) j d (by omega) y jd
    refine le_trans (add_le_add (trial w lo (rs.trans_lt y)) (trial w x (y.trans_le jd))) ?_
    calc
      _ = (w a j + w b d) + ((cost w a r + cost w b s) +
          (cost w (r+1) j + cost w (s+1) d)) := by ac_rfl
      _ ≤ _ := add_le_add wt (add_le_add_right ih (cost w a r + cost w b s))
      _ = _ := by unfold r s; ac_rfl
  · have ih := quadrangle ok a b s r ab x (by omega)
    refine le_trans (add_le_add (trial w (ab.trans x) y) (trial w (show b ≤ r by omega) hi)) ?_
    calc
      _ = (w a j + w b d) + ((cost w a s + cost w b r) +
          (cost w (s+1) j + cost w (r+1) d)) := by ac_rfl
      _ ≤ _ := add_le_add wt (add_le_add_left ih (cost w (s+1) j + cost w (r+1) d))
      _ = _ := by unfold r s; ac_rfl
termination_by d-a
decreasing_by all_goals omega

theorem right (ok : Regular w) {a j d : ℕ} (aj : a < j) (jd : j ≤ d) :
    root w a j ≤ root w a d := by
  obtain ⟨l,u⟩ := position w aj
  obtain ⟨x,y⟩ := position w (aj.trans_le jd)
  by_contra! e
  have q := quadrangle ok (root w a d+1) (root w a j+1) j d (by omega) u jd
  have h := strict w aj x e
  have g := trial w l (u.trans_le jd)
  rw [chosen w aj,score,add_lt_add_iff_left] at h
  rw [chosen w (aj.trans_le jd),add_le_add_iff_left] at g
  have both := add_lt_add_of_lt_of_le h g
  apply (not_le_of_gt both)
  calc
    _ = (cost w a (root w a d) + cost w a (root w a j)) +
      (cost w (root w a d+1) j + cost w (root w a j+1) d) := by ac_rfl
    _ ≤ _ := add_le_add_right q (cost w a (root w a d) + cost w a (root w a j))
    _ = _ := by ac_rfl

theorem left (ok : Regular w) {a b d : ℕ} (ab : a ≤ b) (bd : b < d) :
    root w a d ≤ root w b d := by
  obtain ⟨_,u⟩ := position w (ab.trans_lt bd)
  obtain ⟨x,_⟩ := position w bd
  by_contra! e
  have q := quadrangle ok a b (root w b d) (root w a d) ab x e.le
  have h := strict w (ab.trans_lt bd) (ab.trans x) e
  have g := trial w (x.trans e.le) u
  rw [chosen w (ab.trans_lt bd),score,add_lt_add_iff_left] at h
  rw [chosen w bd,add_le_add_iff_left] at g
  have both := add_lt_add_of_lt_of_le h g
  apply (not_le_of_gt both)
  calc
    _ = (cost w a (root w b d) + cost w b (root w a d)) +
      (cost w (root w b d+1) d + cost w (root w a d+1) d) := by ac_rfl
    _ ≤ _ := add_le_add_left q (cost w (root w b d+1) d + cost w (root w a d+1) d)
    _ = _ := by ac_rfl

def lo (w : Weight α) (i d : ℕ) := root w i (i+d+1)
def hi (w : Weight α) (i d : ℕ) := lo w (i+1) d

theorem bounds (ok : Regular w) (i d : ℕ) :
    i ≤ lo w i d ∧ lo w i d ≤ root w i (i+d+2) ∧
    root w i (i+d+2) ≤ hi w i d ∧ hi w i d < i+d+2 := by
  unfold hi lo
  rw [show i+1+d+1 = i+d+2 by omega]
  exact ⟨(position w (show i < i+d+1 by omega)).1,
    right ok (by omega) (by omega),left ok (by omega) (by omega),
    (position w (show i+1 < i+d+2 by omega)).2⟩

theorem restricted (ok : Regular w) (i d : ℕ) :
    First (score w i (i+d+2)) (lo w i d) (hi w i d) (optimum w i (i+d+2)) := by
  obtain ⟨l,a,b,h⟩ := bounds ok i d
  exact (rule w (show i < i+d+2 by omega)).restrict l a b (by omega)

def band (w : Weight α) (d t : ℕ) := ∑ i ∈ range t, (hi w i d+1-lo w i d)

theorem telescope (ok : Regular w) (d t : ℕ) :
    band w d t + lo w 0 d = t + lo w t d := by
  induction t with
  | zero => simp [band]
  | succ t ih =>
    obtain ⟨_,a,b,_⟩ := bounds ok t d
    unfold band at *
    rw [sum_range_succ]
    unfold hi at *
    omega

def trials (w : Weight α) (n : ℕ) := n + ∑ d ∈ range (n-1), band w d (n-1-d)

private theorem twice_sum (t : ℕ) : 2*(∑ i ∈ range t, i) + t = t*t := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ]; nlinarith

theorem quadratic (ok : Regular w) (n : ℕ) : 2*trials w n + 3*n ≤ 3*n*n + 2 := by
  let m := n-1
  have h (d : ℕ) (hd : d ∈ range m) : band w d (m-d) + d ≤ 2*m := by
    have e := telescope ok d (m-d)
    have lt := mem_range.mp hd
    have p := (position w (show m-d < m-d+d+1 by omega)).2
    unfold lo at e
    omega
  have sum := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at sum
  have id := twice_sum m
  change 2*(n + ∑ d ∈ range m, band w d (m-d)) + 3*n ≤ _
  by_cases e : n = 0
  · subst n; simp [m]
  · have rel : n = m+1 := by omega
    nlinarith

/-- If the extreme intervals on each proper diagonal split off the
outermost singleton, the diagonal sum takes its largest possible value. -/
theorem extremes (ok : Regular w) (m : ℕ)
    (front : ∀ j, 0 < j → j ≤ m → root w 0 j = 0)
    (back : ∀ i, 0 < i → i ≤ m → root w i (m+1) = m) :
    2 * trials w (m+1) = 3*m*(m+1) + 2 := by
  have eq (d : ℕ) (hd : d ∈ range m) : band w d (m-d) + d = 2*m := by
    have t := telescope ok d (m-d)
    have lt := mem_range.mp hd
    unfold lo at t
    rw [Nat.sub_add_cancel (by omega : d ≤ m), Nat.zero_add, front _ (by omega) (by omega),
      back _ (by omega) (by omega)] at t
    omega
  have s := sum_congr rfl eq
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at s
  rw [trials,Nat.add_sub_cancel]
  nlinarith [twice_sum m]

end

/-- Diagonal d stores the answer at (i,i+d) in position i. -/
abbrev Table (α : Type) := Array (ℕ → ℕ × α)

def get (t : Table α) (i j : ℕ) : ℕ × α :=
  (t[j-i]?.getD (fun x => (x,0))) i

def attempt (w : Weight α) (t : Table α) (i j k : ℕ) :=
  w i j + ((get t i k).2 + (get t (k+1) j).2)

def cell (w : Weight α) (t : Table α) (d i : ℕ) :=
  let j := i+d+1
  let h := if d = 0 then i else (get t (i+1) j).1
  argmin (attempt w t i j) (get t i (j-1)).1 h

def diagonal (w : Weight α) (t : Table α) (n d : ℕ) :=
  (Measured.tabulate (fun i : Fin (n-d) => cell w t d i)).map
    (fun v i => if h : i < n-d then v ⟨i,h⟩ else (i,0))

def fill (w : Weight α) (n : ℕ) : ℕ → Measured Probe (Table α)
  | 0 => .pure #[fun i => (i,0)]
  | d+1 => (fill w n d).bind fun t => (diagonal w t n d).map t.push

structure Valid (w : Weight α) (n d : ℕ) (t : Table α) : Prop where
  size : t.size = d+1
  read : ∀ i j, i ≤ j → j ≤ n → j-i ≤ d → get t i j = optimum w i j

variable {t : Table α} {n d : ℕ}

theorem start (w : Weight α) (n : ℕ) : Valid w n 0 #[fun i => (i,0)] := by
  refine ⟨rfl,?_⟩
  intro i j le _ b
  obtain rfl : i = j := by omega
  simp [get,singleton]

theorem Valid.agree (v : Valid w n d t) {i j k : ℕ}
    (room : j ≤ n) (width : j-i = d+1) (lo : i ≤ k) (hi : k < j) :
    attempt w t i j k = score w i j k := by
  rw [attempt,v.read i k lo (by omega) (by omega),
    v.read (k+1) j hi room (by omega)]
  rfl

def width (w : Weight α) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => hi w i d+1-lo w i d

variable [IsOrderedCancelAddMonoid α]

theorem cell_spec (ok : Regular w) (v : Valid w n d t) (i : ℕ) (room : i+d+1 ≤ n) :
    let z := cell w t d i
    z.value = optimum w i (i+d+1) ∧ z.cost = width w i d := by
  dsimp only [cell]
  cases d with
  | zero =>
    rw [show i+0+1-1=i by omega,v.read i i le_rfl (by omega) (by omega),singleton,
      ite_eq_left rfl,width]
    dsimp only
    obtain ⟨best,cost⟩ := argmin_spec (attempt w t i (i+1)) (le_refl i)
    refine ⟨best.unique ?_,by simpa using cost⟩
    have first := rule w (Nat.lt_succ_self i)
    rw [show i.succ - 1 = i by omega] at first
    exact first.congr (fun k l h => (v.agree room (by omega) l (by omega)).symm)
  | succ d =>
    obtain ⟨l,a,b,h⟩ := bounds ok i d
    rw [show i+(d+1)+1=i+d+2 by omega,show i+d+2-1=i+d+1 by omega,
      v.read i (i+d+1) (by omega) (by omega) (by omega),ite_eq_right (by omega),
      v.read (i+1) (i+d+2) (by omega) (by omega) (by omega)]
    have e : hi w i d = (optimum w (i+1) (i+d+2)).1 := by
      rw [hi,lo,show i+1+d+1=i+d+2 by omega]; rfl
    rw [← e]
    obtain ⟨best,cost⟩ := argmin_spec (attempt w t i (i+d+2)) (a.trans b)
    refine ⟨best.unique ?_,?_⟩
    · apply (restricted ok i d).congr
      intro k u p
      exact (v.agree (by omega) (by omega) (l.trans u) (p.trans_lt h)).symm
    · rw [width,show hi w i d+1-lo w i d = hi w i d-lo w i d+1 by omega]
      exact cost

theorem step (ok : Regular w) (v : Valid w n d t) :
    Valid w n (d+1) (t.push (diagonal w t n d).value) := by
  refine ⟨by rw [Array.size_push,v.size],?_⟩
  intro i j ij room width
  by_cases latest : j-i = d+1
  · have good : i < n-d := by omega
    rw [get,Array.getElem?_push,v.size,ite_eq_left latest,Option.getD_some]
    simp only [diagonal,Measured.map,Measured.tabulate_value,dite_eq_left good]
    rw [show j = i+d+1 by omega]
    exact (cell_spec ok v i (by omega)).1
  · rw [get,Array.getElem?_push,v.size,ite_eq_right latest]
    exact v.read i j ij room (by omega)

theorem diagonal_cost (ok : Regular w) (v : Valid w n d t) :
    (diagonal w t n d).cost = ∑ i ∈ range (n-d), width w i d := by
  simp only [diagonal,Measured.map,Measured.tabulate_cost]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro i _
  exact (cell_spec ok v i.val (by have := i.isLt; omega)).2

def spend (w : Weight α) (n d : ℕ) := ∑ r ∈ range d, ∑ i ∈ range (n-r), width w i r

theorem fill_spec (ok : Regular w) (n d : ℕ) :
    let z := fill w n d
    Valid w n d z.value ∧ z.cost = spend w n d := by
  induction d with
  | zero => exact ⟨start w n, by simp [spend,fill,Measured.pure]⟩
  | succ d ih =>
    obtain ⟨v,price⟩ := ih
    refine ⟨step ok v,?_⟩
    simp only [fill,Measured.bind,Measured.map,price,diagonal_cost ok v]
    rw [spend,spend,sum_range_succ]

omit [IsOrderedCancelAddMonoid α] in
theorem spend_eq (w : Weight α) (n : ℕ) : spend w n n = trials w n := by
  cases n with
  | zero => simp [trials,spend]
  | succ n =>
    rw [spend,trials,sum_range_succ',Nat.succ_sub_one,add_comm]
    simp [width,band]

/-- Fill all spans up to n and read the first position of the final diagonal. -/
def solve (w : Weight α) (n : ℕ) := (fill w n n).map (fun t => get t 0 n)

theorem solve_spec (ok : Regular w) (n : ℕ) :
    let z := solve w n
    z.value = optimum w 0 n ∧ z.cost = trials w n ∧ 2*z.cost + 3*n ≤ 3*n*n+2 := by
  obtain ⟨v,c⟩ := fill_spec ok n n
  dsimp only [solve,Measured.map]
  rw [v.read 0 n (Nat.zero_le _) le_rfl (by omega),c,spend_eq]
  exact ⟨rfl,rfl,quadratic ok n⟩

end AlgorithmAnalysis.KnuthTable
