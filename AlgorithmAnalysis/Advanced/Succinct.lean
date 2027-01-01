module
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Succinct bit vectors. Large directories use absolute positions,
small ones use offsets within a large group. Only long groups
materialize all their answers. Other answers use one shared table. -/
@[expose] public section
namespace AlgorithmAnalysis.Succinct
open Finset
abbrev Bits := ℕ → Bool
variable {v : Bits} {n t m i j k a b d : ℕ}

def count (v : Bits) : ℕ → ℕ
  | 0 => 0
  | i+1 => count v i + if v i then 1 else 0

theorem monotone (v : Bits) (l : i≤j) :
    count v i ≤ count v j ∧ count v j ≤ count v i + (j-i) := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j l ih => rw [count]; split <;> omega

theorem split (v : Bits) (i k : ℕ) :
    count v (i+k) = count v i + count (fun j => v (i+j)) k := by
  induction k with
  | zero => simp [count]
  | succ j ih => rw [← Nat.add_assoc,count,ih]; simp [count,Nat.add_assoc]

theorem bounded (v : Bits) (n i : ℕ) : ∃ j, j=n ∨ i<count v (j+1) := ⟨n,.inl rfl⟩
def pos (v : Bits) (n i : ℕ) := Nat.find (bounded v n i)

theorem end_le (v : Bits) (n i : ℕ) : pos v n i ≤ n := Nat.find_min' (bounded v n i) (.inl rfl)

theorem threshold (h : j≤n) : pos v n i < j ↔ i<count v j := by
  constructor
  · intro q
    have e : pos v n i=n ∨ i<count v (pos v n i+1) := Nat.find_spec (bounded v n i)
    exact (e.resolve_left (by omega)).trans_le (monotone _ q).1
  intro e
  cases j with
  | zero => simp [count] at e
  | succ j => exact Nat.lt_succ_of_le (Nat.find_min' (bounded v n i) (m:=j) (.inr e))

theorem order (v : Bits) (n : ℕ) (l : i≤j) : pos v n i ≤ pos v n j := by
  by_contra! z
  have u : pos v n j+1≤n := z.trans_le (end_le v n i)
  exact z.not_ge (Nat.le_of_lt_succ ((threshold (v:=v) (i:=i) u).mpr
    (l.trans_lt ((threshold u).mp (Nat.lt_succ_self (pos v n j)))) : pos v n i < pos v n j+1))

theorem found (e : i<count v n) :
    pos v n i<n ∧ count v (pos v n i)=i ∧ v (pos v n i) := by
  have l : pos v n i<n := (threshold le_rfl).mpr e
  have h : i<count v (pos v n i+1) := (threshold l).mp (Nat.lt_succ_self _)
  have u := mt (threshold (v:=v) (i:=i) l.le).mpr (lt_irrefl _)
  rw [count] at h
  split at h <;> first | omega | exact ⟨l,by omega,by assumption⟩

def slice (v : Bits) (a d : ℕ) := fun j => if j<d then v (a+j) else false

theorem part (l : i≤d) : count v (a+i) = count v a + count (slice v a d) i := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    rw [← Nat.add_assoc,count,ih (by omega)]
    simp [count,slice,show i<d by omega,Nat.add_assoc]

theorem narrow (e : i<count v n) (h : a≤pos v n i) (l : pos v n i<a+d) :
    a+pos (slice v a d) d (i-count v a) = pos v n i := by
  let k := pos v n i-a
  obtain ⟨p,r,u⟩ := found e
  have z : a+k=pos v n i := by unfold k; omega
  have s : k<d := by omega
  have f := part (v:=v) (a:=a) s.le
  rw [z,r] at f
  have t := part (v:=v) (a:=a) (show k+1≤d by omega)
  rw [← Nat.add_assoc,z,count,r,ite_eq_left u] at t
  have b := (threshold (v:=slice v a d) (i:=i-count v a) (show k+1≤d by omega)).mpr (by omega)
  have c := mt (threshold (v:=slice v a d) (i:=i-count v a) s.le).mp (by omega)
  omega

def start (i d : ℕ) := d*(i/d)
theorem block (i : ℕ) (p : 0<d) : start i d≤i ∧ i<start i d+d := by
  unfold start; have := Nat.div_add_mod i d; have := Nat.mod_lt i p; omega

def rank (v : Bits) (t i : ℕ) :=
  let a := start i (t^8)
  let b := start i (t^4)
  count v a + (count v b - count v a) + count (slice v b (t^4)) (i-b)

theorem nested (i t d : ℕ) : start i (t*d) ≤ start i d := by
  rw [Nat.mul_comm t d]
  unfold start
  rw [← Nat.div_div_eq_div_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem ranking (v : Bits) (p : 0<t) (i : ℕ) :
    rank v t i=count v i ∧ count v (start i (t^4))-count v (start i (t^8)) < t^8 := by
  have z : start i (t^8) ≤ start i (t^4) := by
    rw [show t^8=t^4*t^4 by ring]; exact nested _ _ _
  have g := monotone v z
  have e := block i (show 0<t^4 by exact Nat.pow_pos p)
  have h := block i (show 0<t^8 by exact Nat.pow_pos p)
  have y := part (v:=v) (a:=start i (t^4)) (show i-start i (t^4)≤t^4 by omega)
  rw [Nat.add_sub_of_le e.1] at y
  unfold rank; dsimp; omega


def span (v : Bits) (n a b : ℕ) := pos v n (a+b)-pos v n a

def select (v : Bits) (n t i : ℕ) :=
  let a := start i (t^8)
  let b := start i (t^2)
  let y := pos v n a
  if t^16 ≤ span v n a (t^8) then pos v n i
  else if t^4 ≤ span v n b (t^2) then y+(pos v n i-y)
  else
    let z := y+(pos v n b-y)
    z+pos (slice v z (t^4)) (t^4) (i-b)

theorem slot (e : i<count v n) (l : a≤i) (r : i<a+d) :
    pos v n a ≤ pos v n i ∧ pos v n i < pos v n (a+d) := by
  obtain ⟨p,q,t⟩ := found e
  have z : ¬pos v n (a+d)<pos v n i+1 := by
    rw [threshold p,count,q,ite_eq_left t]; omega
  exact ⟨order _ _ l,by omega⟩

theorem selection (p : 0<t) (e : i<count v n) :
    select v n t i=pos v n i ∧
    (span v n (start i (t^8)) (t^8)<t^16 →
      pos v n i-pos v n (start i (t^8)) < t^16) := by
  have g := block i (show 0<t^8 from Nat.pow_pos p)
  have h := block i (show 0<t^2 from Nat.pow_pos p)
  have z : start i (t^8) ≤ start i (t^2) := by
    rw [show t^8=t^6*t^2 by ring]; exact nested _ _ _
  have w := order v n z
  have f := slot e g.1 g.2
  have r := slot e h.1 h.2
  have B := (found (h.1.trans_lt e)).2.1
  refine ⟨?_,by unfold span; omega⟩
  unfold select; dsimp
  rw [Nat.add_sub_of_le w,Nat.add_sub_of_le f.1]
  split
  · rfl
  split
  · rfl
  next l =>
    simpa only [B] using narrow (d:=t^4) e r.1 (by unfold span at l; omega)

/-- The total number of long groups follows by telescoping, including
partially occupied tails. The position list saturates at n. -/
def wide (v : Bits) (n m d k : ℕ) :=
  ((range k).filter fun j => d≤span v n (m*j) m).card

theorem disjoint (v : Bits) (n m d k : ℕ) :
    wide v n m d k * d ≤ pos v n (m*k) := by
  induction k with
  | zero => simp [wide]
  | succ k ih =>
    unfold wide at *
    rw [range_add_one,filter_insert,Nat.mul_succ]
    have q : k∉(range k).filter (fun j => d≤span v n (m*j) m) := by simp
    have l := order v n (Nat.le_add_right (m*k) m)
    split
    next g =>
      rw [card_insert_of_notMem q,Nat.add_mul,one_mul]
      unfold span at g; omega
    exact ih.trans l

def groups (n m : ℕ) := n/m + 1

/-- Bit charges for rank and select combined. Six absolute fields per
large group and four relative fields per small group cover both
directories, tags and indices into the long-answer pools. -/
def overhead (v : Bits) (n t : ℕ) :=
  let big := groups n (t^8)
  let small := groups n (t^2)
  6*big*(32*t^4) + 4*small*(16*t) +
  wide v n (t^8) (t^16) big * t^8 * (32*t^4) +
  wide v n (t^2) (t^4) small * t^2 * (16*t) +
  2^(t^4) * (t^4+1) * (2*(4*t))

def Regime (n t : ℕ) := 2≤t ∧ 2^(2*t^4) ≤ n ∧ n < 2^(32*t^4)

theorem fields (e : Regime n t) :
    n<2^(32*t^4) ∧ t^16<2^(16*t) ∧ t^4<2^(4*t) := by
  have p : t<2^t := Nat.lt_two_pow_self
  refine ⟨e.2.2,?_,?_⟩
  · rw [Nat.mul_comm, pow_mul]; exact Nat.pow_lt_pow_left p (by decide)
  rw [Nat.mul_comm, pow_mul]; exact Nat.pow_lt_pow_left p (by decide)

theorem large (l : 2≤t) : 8*t≤t^4 := by
  have z := Nat.mul_le_mul_right t (Nat.pow_le_pow_left l 3)
  nlinarith only [z]

theorem overhead_bound (v : Bits) (r : Regime n t) :
    t * overhead v n t ≤ 600*n := by
  obtain ⟨e,m,_⟩ := r
  have p : 0<t := by omega
  have x : t ≤ 2^t := Nat.lt_two_pow_self.le
  have y := large e
  have b : t^8≤n := by
    have f := Nat.pow_le_pow_left x 8
    rw [← pow_mul] at f
    exact f.trans ((Nat.pow_le_pow_right (by decide) (by omega : t*8≤2*t^4)).trans m)
  have c : t^2≤n := (Nat.pow_le_pow_right p (by decide : 2≤8)).trans b
  have g (d : ℕ) (h : d ≤ n) : d*groups n d ≤ 2*n := by
    rw [groups,Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le n d; omega
  have u := (Nat.mul_le_mul_right (groups n (t^8))
      (Nat.pow_le_pow_right p (by decide : 5≤8))).trans (g _ b)
  have h := g _ c
  have U := (disjoint v n (t^8) (t^16) (groups n (t^8))).trans (end_le _ _ _)
  have V := (disjoint v n (t^2) (t^4) (groups n (t^2))).trans (end_le _ _ _)
  have q := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide : 13≤16))).trans U
  have z : 2^(t^4) * t^6 ≤ n := by
    have f := Nat.pow_le_pow_left x 6
    rw [← pow_mul] at f
    rw [two_mul,pow_add] at m
    exact (Nat.mul_le_mul_left (2^(t^4)) (f.trans (Nat.pow_le_pow_right (by decide)
      (by omega : t*6≤t^4)))).trans m
  have Z := (Nat.mul_le_mul_left (2^(t^4)) (Nat.pow_le_pow_right p (by decide : 2≤6))).trans z
  unfold overhead; dsimp
  linarith only [u,h,q,V,z,Z,Nat.zero_le n]


theorem tune (e : 2^(2*2^4) ≤ n) : ∃ t, Regime n t := by
  have q : ∃ t : ℕ, n < 2^(2*t^4) := by
    have u : 0<n := (Nat.two_pow_pos _).trans_le e
    have s : n≤n^4 := by simpa using Nat.pow_le_pow_right u (by decide : 1≤4)
    exact ⟨n,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let z := Nat.find q
  have a : n<2^(2*z^4) := Nat.find_spec q
  have b : 2<z := by
    by_contra! u
    exact a.not_ge ((Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 4))).trans e)
  let t := z-1
  have h : t<z := by unfold t; omega
  have m : 2^(2*t^4)≤n := le_of_not_gt (Nat.find_min q h)
  have l := Nat.pow_le_pow_left (show z≤2*t by unfold t; omega) 4
  exact ⟨t,by unfold t; omega,m,a.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩

theorem sublinear (v : Bits) (c : ℕ) (l : 2^(32*(600*c)^4) ≤ n) (r : Regime n t) :
    c * overhead v n t ≤ n := by
  have b : 600*c ≤ t := by
    by_contra! h
    have w := Nat.pow_le_pow_left h.le 4
    exact r.2.2.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 32 w)).trans l)
  have h := (Nat.mul_le_mul_right (overhead v n t) b).trans (overhead_bound v r)
  nlinarith only [h]

end AlgorithmAnalysis.Succinct
