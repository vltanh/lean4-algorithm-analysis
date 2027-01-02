module
public import AlgorithmAnalysis.DataStructures.RangeSums
public import AlgorithmAnalysis.Core.Tabulate

/-!
# Rectangle sums and four-corner difference updates
The horizontal scan runs once per row. The vertical scan skips the zero
column, so exactly two additions per input cell suffice.
-/
@[expose] public section
namespace AlgorithmAnalysis.Rectangle
open Measured RangeSums Finset
abbrev Grid := ℕ → ℕ → ℤ

def column {h : ℕ} (rows : Fin h → Array ℤ) (j i : ℕ) :=
  if a : i < h then readArray (rows ⟨i,a⟩) (j+1) else 0

def unpack {w : ℕ} (cols : Fin w → Array ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => if a : j < w then readArray (cols ⟨j,a⟩) i else 0

def build (x : Grid) (h w : ℕ) : Measured Addition Grid :=
  (tabulate fun i : Fin h => scan (x i) w).bind fun rows =>
    (tabulate fun j : Fin w => scan (column rows j) h).map unpack

def Table (a x : Grid) (h w : ℕ) :=
  ∀ i ≤ h, ∀ j ≤ w, a i j = ∑ r ∈ range i, ∑ c ∈ range j, x r c

theorem build_spec (x : Grid) (h w : ℕ) :
    Table (build x h w).value x h w ∧ (build x h w).cost = 2*h*w := by
  simp only [build,Measured.bind,Measured.map,tabulate_value,tabulate_cost]
  constructor
  · intro i hi j hj
    cases j with
    | zero => simp [unpack]
    | succ j =>
      rw [unpack,dite_eq_left (show j < w by omega), (scan_spec _ _).1.2 i hi]
      apply sum_congr rfl
      intro r hr
      rw [column,dite_eq_left (lt_of_lt_of_le (mem_range.mp hr) hi)]
      exact (scan_spec _ _).1.2 _ hj
  · simp [fun x n => (scan_spec x n).2,two_mul,add_mul,Nat.mul_comm]

def query (a : Grid) (t b l r : ℕ) : Measured Read ℤ :=
  (tick Read (a b r)).bind fun p =>
    (tick Read (a b l)).bind fun q =>
      (tick Read (a t r)).bind fun u => tick Read (p-q-u+a t l)

theorem Table.query_spec {a x : Grid} {h w t b l r : ℕ} (ok : Table a x h w)
    (tb : t ≤ b) (bh : b ≤ h) (lr : l ≤ r) (rw' : r ≤ w) :
    (query a t b l r).value = ∑ i ∈ Ico t b, ∑ j ∈ Ico l r, x i j ∧
    (query a t b l r).cost = 4 := by
  refine ⟨?_,rfl⟩
  simp only [query,Measured.bind,tick,ok _ bh _ rw',ok _ bh _ (lr.trans rw'),
    ok _ (tb.trans bh) _ rw',ok _ (tb.trans bh) _ (lr.trans rw'),
    sum_Ico_eq_sub _ tb,sum_Ico_eq_sub _ lr,sum_sub_distrib]
  omega

def corner (x : Grid) (a b : ℕ) (v : ℤ) : Measured Write Grid :=
  tick Write (fun i => if a = i then bump (x i) b v else x i)

def total (x : Grid) (i j : ℕ) := ∑ r ∈ range i, ∑ c ∈ range j, x r c

theorem corner_spec (x : Grid) (a b : ℕ) (v : ℤ) (i j : ℕ) :
    total (corner x a b v).value i j = total x i j + if a < i ∧ b < j then v else 0 := by
  have row : (fun r => ∑ c ∈ range j, (corner x a b v).value r c) =
      bump (fun r => ∑ c ∈ range j, x r c) a (if b < j then v else 0) := by
    funext r
    by_cases h : a = r
    · subst r
      simpa only [corner,tick,ite_true,show a = a from rfl,bump] using sum_bump (x a) b v j
    · simp [corner,tick,h,bump]
  unfold total
  rw [row,sum_bump]
  split_ifs <;> omega

def update (x : Grid) (t b l r : ℕ) (v : ℤ) : Measured Write Grid :=
  (corner x t l v).bind fun p =>
    (corner p b l (-v)).bind fun q =>
      (corner q t r (-v)).bind fun z => corner z b r v

theorem update_spec (x : Grid) {t b l r : ℕ} (tb : t ≤ b) (lr : l ≤ r)
    (v : ℤ) (i j : ℕ) :
    total (update x t b l r v).value (i+1) (j+1) =
      total x (i+1) (j+1) + (if t ≤ i ∧ i < b ∧ l ≤ j ∧ j < r then v else 0) ∧
    (update x t b l r v).cost = 4 := by
  refine ⟨?_,rfl⟩
  simp only [update,Measured.bind,corner_spec]
  split_ifs <;> omega

end AlgorithmAnalysis.Rectangle
