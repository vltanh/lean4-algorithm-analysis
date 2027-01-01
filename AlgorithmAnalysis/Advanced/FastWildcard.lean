module
public import AlgorithmAnalysis.Advanced.Butterfly
public import AlgorithmAnalysis.Advanced.Convolution
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Log

/-! Overlapping blocks of exact correlations. Roots and inverses are
table inputs. No division by the transform length is necessary. -/
@[expose] public section
namespace AlgorithmAnalysis.FastWildcard
open Finset RadixTwo
variable {R : Type} [Field R] [CharZero R]

/-- A coherent table of primitive dyadic roots. -/
structure Roots (R : Type) [Field R] where
  z : ℕ → R
  square : ∀ k, z (k+1) ^ 2 = z k
  half : ∀ k, z (k+1) ^ (2^k : ℕ) = -1
  full : ∀ k, z k ^ (2^k : ℕ) = 1
  distinct : ∀ k i j, i < 2^k → j < 2^k → z k ^ i = z k ^ j → i = j

variable (r : Roots R)
def pos (k i : ℕ) := r.z k ^ i
def neg (k i : ℕ) := (r.z k ^ i)⁻¹

omit [CharZero R] in
theorem grid : Grid (pos r) := by
  constructor
  · intro k i _
    unfold pos
    rw [← pow_mul, pow_mul', r.square]
  · intro k i _
    unfold pos
    rw [pow_add, r.half,mul_neg_one]

omit [CharZero R] in
theorem reverse_grid : Grid (neg r) := by
  constructor
  · intro k i h
    exact (inv_pow _ _).trans (congrArg Inv.inv ((grid r).square k i h))
  · intro k i h
    exact (congrArg Inv.inv ((grid r).opposite k i h)).trans inv_neg

omit [CharZero R] in
theorem orthogonal (k u v : ℕ) (hu : u < 2^k) (hv : v < 2^k) :
    ∑ j ∈ range (2^k), (pos r k u * neg r k v)^j =
      if u = v then (↑(2^k : ℕ) : R) else 0 := by
  have p : r.z k ≠ 0 := by
    intro h
    have e := r.full k
    rw [h,zero_pow (Nat.two_pow_pos k).ne'] at e
    exact zero_ne_one e
  have nv := pow_ne_zero v p
  unfold pos neg
  split
  next h => simp [h,mul_inv_cancel₀ nv]
  next h =>
    have ne : r.z k ^ u * (r.z k ^ v)⁻¹ ≠ 1 :=
      fun e => h (r.distinct k u v hu hv ((mul_inv_eq_one₀ nv).mp e))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr ne)
    rw [geom_sum_mul,mul_pow,inv_pow,← pow_mul,← pow_mul, pow_mul',pow_mul' _ v,
        r.full]
    simp

def corr (k : ℕ) (a b : ℕ → R) :=
  let A := fft (pos r) k a
  let B := fft (neg r) k b
  let C := fft (pos r) k (fun j => A.value j * B.value j)
  (⟨C.value,A.cost+B.cost+C.cost⟩ : Measured Butterfly (ℕ → R))

omit [CharZero R] in
theorem term (k i t j l : ℕ) (a b : R) :
    a * pos r k j ^ i * (b * neg r k j ^ t) * pos r k l ^ j =
      a*b * (pos r k (i+l)*neg r k t)^j := by
  unfold pos neg
  rw [mul_pow,pow_add,mul_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,
    mul_comm j i,mul_comm j t,pow_mul,pow_mul]
  ring


omit [CharZero R] in
theorem recover (k m l : ℕ) (a b : ℕ → R) (room : 2*m ≤ 2^k) (hl : l < m)
    (pad : ∀ i, m ≤ i → a i = 0) :
    (corr r k a b).value l = (↑(2^k : ℕ) : R) * ∑ i ∈ range m, a i * b (l+i) := by
  dsimp only [corr]
  rw [correct _ (grid r) _ _ _ (by omega)]
  unfold eval
  have ex (j : ℕ) (hj : j ∈ range (2^k)) :
      (fft (pos r) k a).value j * (fft (neg r) k b).value j * pos r k l ^ j =
        ∑ i ∈ range m, ∑ t ∈ range (2^k),
          a i * b t * (pos r k (i+l)*neg r k t)^j := by
    rw [correct _ (grid r) _ _ _ (mem_range.mp hj),
        correct _ (reverse_grid r) _ _ _ (mem_range.mp hj)]
    unfold eval
    rw [← sum_subset (range_mono (show m ≤ 2^k by omega))
      (f := fun i => a i * pos r k j ^ i) (by
        intro i _ h
        simp [pad i (by simpa using h)])]
    simp only [sum_mul,mul_sum,term]
    rw [sum_comm]
  rw [sum_congr rfl ex,sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hm := mem_range.mp hi
  have h : i+l < 2^k := by omega
  rw [sum_comm]
  have ed (t : ℕ) (ht : t ∈ range (2^k)) :
      ∑ j ∈ range (2^k), a i * b t * (pos r k (i+l)*neg r k t)^j =
        if i+l = t then a i * b t * (↑(2^k : ℕ) : R) else 0 := by
    rw [← mul_sum,orthogonal r k _ _ h (mem_range.mp ht),mul_ite,mul_zero]
  rw [sum_congr rfl ed,sum_ite_eq,ite_eq_left (mem_range.mpr h),add_comm i l,mul_comm]

def block (x y : ℕ → ℕ) (m start k a b : ℕ) :=
  corr r k (fun i => if i < m then (x i : R)^a else 0)
    (fun i => (y (start+i) : R)^b)

omit [CharZero R] in
theorem at_offset (x y : ℕ → ℕ) (m start k a b l : ℕ) (room : 2*m ≤ 2^k) (hl : l < m) :
    (block r x y m start k a b).value l =
      (↑(2^k : ℕ) : R) * (Wildcard.corr x y m (start+l) a b : ℤ) := by
  rw [block,recover r k m l _ _ room hl (by intro i hi; simp [Nat.not_lt.mpr hi])]
  unfold Wildcard.corr
  push_cast
  congr 1
  exact sum_congr rfl fun i h => by simp [mem_range.mp h,add_assoc]


inductive Arithmetic
def depth (m : ℕ) := Nat.clog 2 m + 1
theorem capacity (m : ℕ) (hm : 0 < m) :
    2*m ≤ 2^depth m ∧ 2^depth m ≤ 4*m := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) m
  unfold depth
  rw [pow_succ]
  by_cases g : m = 1
  · simp [g]
  have s := Nat.pow_pred_clog_lt_self 2 (show 1 < m by omega)
  have k := Nat.clog_pos (by decide : 1 < 2) (show 1 < m by omega)
  have t : 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m).pred * 2 := by
    rw [← pow_succ,show (Nat.clog 2 m).pred + 1 = Nat.clog 2 m from Nat.succ_pred_eq_of_pos k]
  omega

omit [CharZero R] in
theorem butterflies (x y : ℕ → ℕ) (m start k a b : ℕ) :
    2*(block r x y m start k a b).cost = 3*(k*2^k) := by
  dsimp only [block,corr]
  rw [mul_add,mul_add,cost,cost,cost]
  omega

variable [DecidableEq R]

def batch (x y : ℕ → ℕ) (m start : ℕ) : Measured Arithmetic (Fin m → Bool) :=
  let k := depth m
  let u := block r x y m start k 3 1
  let v := block r x y m start k 1 3
  let w := block r x y m start k 2 2
  ⟨cache (fun i : Fin m => decide (u.value i + v.value i - 2*w.value i = 0)),
   3*(u.cost+v.cost+w.cost)+15*2^k+4*m⟩

def allBlocks (x y : ℕ → ℕ) (m n : ℕ) :=
  Measured.tabulate fun j : Fin (n/m) => batch r x y m (m*j.val)

theorem covered (m n l : ℕ) (hm : 0 < m) (valid : l+m ≤ n) : l/m < n/m := by
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [Nat.succ_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self l m) m).trans valid

theorem match_iff (x y : ℕ → ℕ) (m n l : ℕ) (hm : 0 < m) (valid : l+m ≤ n) :
    (allBlocks r x y m n).value ⟨l/m,covered m n l hm valid⟩ ⟨l%m,Nat.mod_lt _ hm⟩ = true ↔
    ∀ i < m, x i = 0 ∨ y (l+i) = 0 ∨ x i = y (l+i) := by
  have H := (capacity m hm).1
  have L := Nat.mod_lt l hm
  simp only [allBlocks,Measured.tabulate_value,batch,cache_at,decide_eq_true_eq,
    at_offset r x y m _ _ _ _ _ H L,Nat.div_add_mod]
  rw [← Wildcard.match_iff]
  have e : (↑(2^depth m : ℕ) : R) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (depth m)).ne'
  have cast : Wildcard.score x y m l = 0 ↔ (Wildcard.score x y m l : R) = 0 := by norm_cast
  rw [cast]
  rw [← mul_eq_zero_iff_left e (b := (Wildcard.score x y m l : R))]
  unfold Wildcard.score
  push_cast
  ring_nf

omit [CharZero R] in
theorem price (x y : ℕ → ℕ) (m start : ℕ) (hm : 0 < m) :
    (batch r x y m start).cost ≤ 118*(depth m*m) := by
  have b := (capacity m hm).2
  have p := Nat.mul_le_mul_left (depth m) b
  rw [mul_left_comm (depth m) 4 m] at p
  have d := Nat.le_mul_of_pos_left m (show 0 < depth m from Nat.succ_pos _)
  have a := butterflies r x y m start (depth m) 3 1
  have c := butterflies r x y m start (depth m) 1 3
  have f := butterflies r x y m start (depth m) 2 2
  dsimp only [batch]
  omega

omit [CharZero R] in
theorem total (x y : ℕ → ℕ) (m n : ℕ) (hm : 0 < m) :
    (allBlocks r x y m n).cost ≤ 118 * (Nat.clog 2 m + 1) * n := by
  rw [allBlocks,Measured.tabulate_cost]
  refine (sum_le_sum (s := univ) (fun j _ => price r x y m (m*j.val) hm)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  calc
    _ = 118 * (Nat.clog 2 m + 1) * (n/m*m) := by unfold depth; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end AlgorithmAnalysis.FastWildcard
