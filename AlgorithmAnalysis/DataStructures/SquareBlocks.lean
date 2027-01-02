module
public import AlgorithmAnalysis.DataStructures.RangeSums
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Nat.Sqrt

/-!
# Square-root decomposition for signed sums

Only complete blocks are cached. A query scans the two incomplete fringes
and reads one sum for each intervening block. The analysis counts array
reads for queries and writes for updates. With width `sqrt n + 1` the sharp
query bound within a fixed square-root class `r` is `3*r - 1`.
-/

@[expose] public section
namespace AlgorithmAnalysis.SquareBlocks
open RangeSums Measured Finset

structure Index where
  entries : Array ℤ
  sums : Array ℤ

def block (w : ℕ) (f : ℕ → ℤ) (j : ℕ) := ∑ i ∈ Ico (j*w) ((j+1)*w), f i

structure Valid (w : ℕ) (a : Index) : Prop where
  size : a.sums.size = a.entries.size / w
  sum : ∀ j < a.sums.size, readArray a.sums j = block w (readArray a.entries) j

/-- Read one cell for each index, adding it to the accumulated sum. -/
def scan (a : Array ℤ) (lo : ℕ) : ℕ → Measured Read ℤ
  | 0 => .pure 0
  | n+1 => (scan a lo n).bind fun s => tick Read (s + readArray a (lo+n))

theorem scan_spec (a : Array ℤ) (lo len : ℕ) :
    (scan a lo len).value = ∑ i ∈ Ico lo (lo+len), readArray a i ∧
    (scan a lo len).cost = len := by
  induction len with
  | zero => simp [scan,Measured.pure]
  | succ n ih =>
    rw [scan,Nat.add_succ,sum_Ico_succ_top (Nat.le_add_right _ _)]
    simp only [Measured.bind,tick,ih.1,ih.2,and_self]

def build (w : ℕ) (a : Array ℤ) : Measured Read Index :=
  (tabulate fun j : Fin (a.size/w) => scan a (j.val*w) w).map fun sums =>
    ⟨a,Array.ofFn sums⟩

theorem build_spec (w : ℕ) (a : Array ℤ) :
    Valid w (build w a).value ∧ (build w a).value.entries = a ∧
    (build w a).cost = a.size/w*w := by
  simp only [build,Measured.map,tabulate_value,tabulate_cost]
  refine ⟨⟨Array.size_ofFn,?_⟩,trivial,?_⟩
  · intro j hj
    simp only [Array.size_ofFn] at hj
    simp [readArray, hj, (scan_spec _ _ _).1,block,Nat.succ_mul]
  · simp [fun i => (scan_spec a i w).2]

variable {a : Index} {w : ℕ}

theorem changed {w : ℕ} (hw : 0 < w) (f : ℕ → ℤ) (i : ℕ) (d : ℤ) :
    block w (bump f i d) = bump (block w f) (i/w) d := by
  funext j
  have e : i/w=j ↔ j*w ≤ i ∧ i < (j+1)*w := by
    rw [← Nat.le_div_iff_mul_le hw,← Nat.div_lt_iff_lt_mul hw]
    omega
  simp only [bump,block]
  simp only [e]
  change (∑ k ∈ Ico (j*w) ((j+1)*w), bump f i d k) = _
  have le : j*w ≤ (j+1)*w := Nat.mul_le_mul_right w (Nat.le_succ _)
  rw [sum_Ico_eq_sub _ le,sum_bump,sum_bump,sum_Ico_eq_sub _ le]
  split_ifs <;> omega

def add (w : ℕ) (a : Index) (i : ℕ) (d : ℤ) : Measured Write Index :=
  (increment a.entries i d).bind fun xs =>
    if i/w < a.sums.size then (increment a.sums (i/w) d).map (⟨xs,·⟩)
    else .pure ⟨xs,a.sums⟩

theorem Valid.add_spec (v : Valid w a) (hw : 0 < w) {i : ℕ} (hi : i < a.entries.size) (d : ℤ) :
    let z := add w a i d
    Valid w z.value ∧ z.value.entries.size = a.entries.size ∧
    readArray z.value.entries = bump (readArray a.entries) i d ∧
    z.cost = 1 + if i/w < a.sums.size then 1 else 0 := by
  have size (a : Array ℤ) (j : ℕ) : (increment a j d).value.size = a.size :=
    Array.size_setIfInBounds
  simp only [add,Measured.bind]
  split
  next h =>
    simp only [Measured.map,size,increment_spec _ hi]
    refine ⟨⟨by rw [size,size,v.size],?_⟩,trivial,trivial,rfl⟩
    intro j hj
    rw [size] at hj
    rw [increment_spec _ hi,changed hw,increment_spec _ h]
    simp only [bump,v.sum _ hj]
  next h =>
    simp only [Measured.pure,size,increment_spec _ hi]
    refine ⟨⟨by rw [size,v.size],?_⟩,trivial,trivial,rfl⟩
    intro j hj
    change j < a.sums.size at hj
    rw [increment_spec _ hi,changed hw,bump,ite_eq_right (by omega),v.sum j hj]

theorem Valid.complete (v : Valid w a) {p q : ℕ} (pq : p ≤ q) (hq : q ≤ a.sums.size) :
    (∑ j ∈ Ico p q, readArray a.sums j) = ∑ i ∈ Ico (p*w) (q*w), readArray a.entries i := by
  induction pq with
  | refl => simp
  | @step j hj ih =>
    rw [sum_Ico_succ_top hj,ih (by omega),v.sum j hq,block,
        sum_Ico_consecutive _ (Nat.mul_le_mul_right w hj) (Nat.mul_le_mul_right w (Nat.le_succ _))]

def first (w l : ℕ) := l/w + if l%w=0 then 0 else 1

theorem cover {w : ℕ} (hw : 0 < w) (l : ℕ) :
    l ≤ first w l * w ∧ first w l * w < l+w ∧ (first w l=0 → l=0) := by
  have d := Nat.div_add_mod l w
  rw [Nat.mul_comm] at d
  have := Nat.mod_lt l hw
  unfold first
  split
  · rw [Nat.add_zero]
    exact ⟨by omega,by omega,fun h => by rw [h,Nat.zero_mul] at d; omega⟩
  · rw [Nat.succ_mul]
    exact ⟨by omega,by omega,fun hz => False.elim (Nat.succ_ne_zero _ hz)⟩

def query (w : ℕ) (a : Index) (l r : ℕ) : Measured Read ℤ :=
  let p := first w l
  let q := r/w
  if p ≤ q then
    (scan a.entries l (p*w-l)).bind fun f =>
      (scan a.sums p (q-p)).bind fun u =>
        (scan a.entries (q*w) (r-q*w)).map fun b => f + u + b
  else scan a.entries l (r-l)

theorem Valid.query_spec (v : Valid w a) (hw : 0 < w) {l r : ℕ}
    (le : l ≤ r) (hr : r ≤ a.entries.size) :
    let z := query w a l r
    z.value = ∑ i ∈ Ico l r, readArray a.entries i ∧
    z.cost ≤ 2*(w-1) + a.entries.size/w := by
  let p := first w l
  let q := r/w
  obtain ⟨front,short,_⟩ := cover hw l
  have back : q*w ≤ r := Nat.div_mul_le_self _ _
  have next : r < (q+1)*w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at next
  have endpos : q ≤ a.entries.size/w := Nat.div_le_div_right hr
  unfold query
  dsimp only
  split
  next h =>
    have mid : p*w ≤ q*w := Nat.mul_le_mul_right _ h
    unfold q at back next endpos mid
    have e := v.complete h (by rw [v.size]; exact endpos)
    simp only [Measured.bind,Measured.map,(scan_spec _ _ _).1,(scan_spec _ _ _).2,
      Nat.add_sub_of_le front,Nat.add_sub_of_le h,Nat.add_sub_of_le back,e]
    exact ⟨by rw [sum_Ico_consecutive _ front mid,sum_Ico_consecutive _ (front.trans mid) back],
      by omega⟩
  next h =>
    have under : r < first w l*w := (Nat.div_lt_iff_lt_mul hw).mp (by omega)
    rw [(scan_spec _ _ _).1,(scan_spec _ _ _).2,Nat.add_sub_of_le le]
    have width : r-l ≤ w-1 := by omega
    exact ⟨rfl,width.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_add_right _ _))⟩


theorem cost_eq (w : ℕ) (a : Index) (l r : ℕ) :
    let p := first w l
    let q := r/w
    (query w a l r).cost =
      if p ≤ q then p*w-l + ((q-p)+(r-q*w)) else r-l := by
  simp only [query]
  split <;> simp only [Measured.bind, Measured.map,(scan_spec _ _ _).2]

/-- When both fringes are nonempty, the first fringe prevents the
first complete block from being read as a unit. -/
theorem sqrt_bound {r : ℕ} (size : a.entries.size.sqrt = r)
    {l u : ℕ} (hi : u ≤ a.entries.size) :
    (query (r+1) a l u).cost ≤ 3*r-1 := by
  have q : u/(r+1) ≤ r := by
    have lt := Nat.lt_succ_sqrt a.entries.size
    rw [size] at lt
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr (hi.trans_lt lt))
  have back : u < u/(r+1)*(r+1)+(r+1) := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mp (Nat.lt_succ_self _)
  obtain ⟨_,left,_⟩ := cover (show 0 < r+1 from Nat.succ_pos r) l
  rw [cost_eq]
  split
  next le =>
    by_cases h : first (r+1) l=0
    · rw [h,Nat.zero_mul]; omega
    · omega
  next gt =>
    have short : u < first (r+1) l*(r+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mp (lt_of_not_ge gt)
    omega

/-- Inputs just below the next square attain the bound, using the
suffix starting at position one. For the empty input use the empty range. -/
theorem sqrt_sharp (r : ℕ) (a : Index) (size : a.entries.size = r*(r+1)+r) :
    a.entries.size.sqrt = r ∧
    ∃ l u, l ≤ u ∧ u ≤ a.entries.size ∧ (query (r+1) a l u).cost = 3*r-1 := by
  have lt : a.entries.size < (r+1)*(r+1) := by rw [Nat.succ_mul,size]; omega
  refine ⟨le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr lt))
    (Nat.le_sqrt.mpr (by rw [size,Nat.mul_succ]; omega)),?_⟩
  by_cases z : r = 0
  · subst r
    exact ⟨0,0,le_rfl,Nat.zero_le _,rfl⟩
  have div : a.entries.size/(r+1) = r :=
    Nat.div_eq_of_lt_le (by rw [size]; omega) lt
  have p : first (r+1) 1 = 1 := by
    have h : 1 < r+1 := by omega
    simp [first,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
  refine ⟨1,a.entries.size,by omega,le_rfl,?_⟩
  rw [cost_eq]
  rw [p,div,ite_eq_left (by omega),Nat.one_mul,size]
  omega

end AlgorithmAnalysis.SquareBlocks
