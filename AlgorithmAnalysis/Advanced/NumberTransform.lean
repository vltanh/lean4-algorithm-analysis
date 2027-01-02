module
public import AlgorithmAnalysis.Advanced.Butterfly
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum

/-!
# Number theoretic transforms of bounded depth

A primitive root of the requested order supplies every butterfly factor
by striding through a table of consecutive powers. The characteristic of
the field need only allow this root. In particular residues modulo a prime
can be used directly.
-/

@[expose] public section
namespace AlgorithmAnalysis.NumberTransform
open Measured Finset RadixTwo
variable {K : Type} [Field K] {w : K} {k d i : ℕ}

/-- For a positive depth, check the full power and the halfway power. -/
theorem primitive (full : w ^ (2^(k+1) : ℕ) = 1) (half : w ^ (2^k : ℕ) ≠ 1) :
    IsPrimitiveRoot w (2^(k+1)) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  obtain ⟨m,le,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one full)
  have gt : k < m := by
    by_contra! h
    exact half (orderOf_dvd_iff_pow_eq_one.mp (e.symm ▸ Nat.pow_dvd_pow 2 h))
  rw [e, show m = k+1 by omega]

theorem halfway (h : IsPrimitiveRoot w (2^(d+1))) : w^(2^d : ℕ) = -1 :=
  (h.pow (Nat.two_pow_pos _) (pow_succ _ _)).eq_neg_one_of_two_right

theorem length_ne_zero (h : IsPrimitiveRoot w (2^k)) : ((2^k : ℕ) : K) ≠ 0 := by
  cases k with
  | zero => simp
  | succ d =>
    have ne : (2 : K) ≠ 0 := by
      intro e
      apply h.pow_ne_one_of_pos_of_lt (Nat.two_pow_pos d).ne'
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      rw [halfway h, neg_eq_iff_add_eq_zero, one_add_one_eq_two, e]
    rw [Nat.cast_pow, Nat.cast_two]
    exact pow_ne_zero _ ne

inductive Product | multiply

def powers (w : K) : ℕ → Measured Product (Array K)
  | 0 => .pure #[1]
  | n+1 => (powers w n).bind fun a => tick Product (a.push ((a[n]?).getD 0 * w))

theorem powers_spec (w : K) (n : ℕ) :
    (powers w n).cost = n ∧ (powers w n).value.size = n+1 ∧
    ∀ i ≤ n, (powers w n).value[i]? = some (w^i) := by
  induction n with
  | zero => simp [powers, Measured.pure]
  | succ n ih =>
    simp only [powers, Measured.bind, tick_cost, ih.1, tick_value, Array.size_push, ih.2.1,
      ih.2.2 n le_rfl, Option.getD_some, true_and]
    intro i hi
    rw [Array.getElem?_push, ih.2.1]
    split
    next eq => rw [eq, pow_succ]
    next => exact ih.2.2 _ (by omega)

def table (w : K) (k : ℕ) : Measured Product (ℕ → K) :=
  (powers w (2^k-1)).map fun a i => (a[i]?).getD 0

theorem table_value (w : K) (k : ℕ) (hi : i < 2^k) : (table w k).value i = w^i := by
  simp [table, Measured.map, (powers_spec w (2^k-1)).2.2 i (by omega)]

@[simp] theorem table_cost (w : K) (k : ℕ) : (table w k).cost = 2^k-1 :=
  (powers_spec w _).1

def grid (k : ℕ) (p : ℕ → K) (d i : ℕ) := p (2^(k-d) * i)

theorem level (w : K) (le : d ≤ k) (hi : i < 2^d) :
    grid k (table w k).value d i = (w ^ (2^(k-d) : ℕ)) ^ i := by
  have bound : 2^(k-d) * i < 2^k := by
    have lt := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos (k-d))
    rwa [← pow_add, Nat.sub_add_cancel le] at lt
  rw [grid, table_value w k bound, pow_mul]

theorem square (w : K) (le : d+1 ≤ k) (hi : i < 2^d) :
    grid k (table w k).value (d+1) i ^ 2 = grid k (table w k).value d i := by
  have lt := hi.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d))
  rw [level _ le lt, level _ (by omega : d ≤ k) hi, pow_right_comm, ← pow_mul w,
    ← pow_succ, show k-(d+1)+1 = k-d by omega]

theorem opposite (h : IsPrimitiveRoot w (2^k)) (le : d+1 ≤ k) (hi : i < 2^d) :
    grid k (table w k).value (d+1) (i+2^d) = -grid k (table w k).value (d+1) i := by
  have hi' : i+2^d < 2^(d+1) := by rw [pow_succ]; omega
  have root : IsPrimitiveRoot (w^(2^(k-(d+1)) : ℕ)) (2^(d+1)) :=
    h.pow (Nat.two_pow_pos _) (by rw [← pow_add, Nat.sub_add_cancel le])
  rw [level _ le hi', level _ le (by omega : i < 2^(d+1)), pow_add, halfway root,
    mul_neg_one]

/-- Correctness is needed only through the requested depth. -/
theorem bounded (h : IsPrimitiveRoot w (2^k)) (le : d ≤ k)
    (a : ℕ → K) (hi : i < 2^d) :
    (fft (grid k (table w k).value) d a).value i =
      eval a (2^d) (grid k (table w k).value d i) := by
  induction d generalizing a i with
  | zero => simp [fft, eval]
  | succ d ih =>
    simp only [fft, materialize_exact, cache_at]
    rw [pow_succ' 2 d, parity]
    have prev : d ≤ k := by omega
    split
    next lt => rw [ih prev _ lt, ih prev _ lt, square _ le lt]
    next ge =>
      rw [pow_succ] at hi
      have lt : i-2^d < 2^d := by omega
      rw [dite_eq_left lt, ih prev _ lt, ih prev _ lt]
      have op := opposite h le lt
      rw [Nat.sub_add_cancel (Nat.le_of_not_gt ge)] at op
      rw [op, neg_sq, square _ le lt, neg_mul, sub_eq_add_neg]

def transform (k : ℕ) (p a : ℕ → K) :=
  (fft (grid k p) k a).reprice Product 1

theorem transform_value (h : IsPrimitiveRoot w (2^k)) (a : ℕ → K) (hi : i < 2^k) :
    (transform k (table w k).value a).value i = eval a (2^k) (w^i) := by
  simp [transform, reprice, bounded h le_rfl a hi, level w le_rfl hi]

theorem transform_cost (k : ℕ) (p a : ℕ → K) :
    2 * (transform k p a).cost = k * 2^k := by
  simpa [transform, reprice] using RadixTwo.cost (grid k p) k a

def ntt (k : ℕ) (w : K) (a : ℕ → K) :=
  (table w k).bind fun p => transform k p a

theorem ntt_value (h : IsPrimitiveRoot w (2^k)) (a : ℕ → K) (hi : i < 2^k) :
    (ntt k w a).value i = ∑ j ∈ range (2^k), a j * (w^i)^j :=
  transform_value h a hi

theorem ntt_cost (k : ℕ) (w : K) (a : ℕ → K) :
    (ntt k w a).cost = (2^k-1) + k*2^k/2 := by
  simp only [ntt, Measured.bind, table_cost]
  rw [← transform_cost k (table w k).value a, Nat.mul_div_cancel_left _ (by decide)]

theorem orthogonality (h : IsPrimitiveRoot w (2^k)) {j : ℕ} (hi : i < 2^k) (hj : j < 2^k) :
    ∑ t ∈ range (2^k), (w^i * (w^j)⁻¹)^t = if i = j then ((2^k : ℕ) : K) else 0 := by
  have nz := pow_ne_zero j (h.ne_zero (Nat.two_pow_pos k).ne')
  split
  next e => simp [e, mul_inv_cancel₀ nz]
  next ne =>
    have no : w^i * (w^j)⁻¹ ≠ 1 := fun e => ne (h.pow_inj hi hj ((mul_inv_eq_one₀ nz).mp e))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr no)
    rw [geom_sum_mul, mul_pow, inv_pow, pow_right_comm w i, pow_right_comm w j, h.pow_eq_one]
    simp

def inverse (k : ℕ) (w : K) (y : ℕ → K) :=
  let scale := ((2^k : ℕ) : K)⁻¹
  (ntt k w⁻¹ y).bind fun v => materialize Product fun i : Fin (2^k) => scale * v i

theorem inverse_cost (k : ℕ) (w : K) (y : ℕ → K) :
    (inverse k w y).cost = (2^k-1) + k*2^k/2 + 2^k := by
  simp only [inverse, Measured.bind, ntt_cost, materialize_exact]

theorem recover (h : IsPrimitiveRoot w (2^k)) (a y : ℕ → K)
    (samples : ∀ i, i < 2^k → y i = eval a (2^k) (w^i)) (j : Fin (2^k)) :
    (inverse k w y).value j = a j := by
  simp only [inverse, Measured.bind, materialize_exact, cache_at, ntt_value h.inv _ j.isLt]
  have ex (t) (ht : t ∈ range (2^k)) :
      y t * (w⁻¹^j.val)^t =
      ∑ i ∈ range (2^k), a i * (w^i * (w^j.val)⁻¹)^t := by
    rw [samples t (mem_range.mp ht), eval, sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [mul_assoc, mul_pow, inv_pow, pow_right_comm w t]
  rw [sum_congr rfl ex, sum_comm]
  have part (i) (hi : i ∈ range (2^k)) :
      ∑ t ∈ range (2^k), a i * (w^i * (w^j.val)⁻¹)^t =
      if i = j.val then a i * ((2^k : ℕ) : K) else 0 := by
    rw [← mul_sum, orthogonality h (mem_range.mp hi) j.isLt, mul_ite, mul_zero]
  rw [sum_congr rfl part, sum_ite_eq', ite_eq_left (mem_range.mpr j.isLt), mul_comm (a _),
    inv_mul_cancel_left₀ (length_ne_zero h)]

theorem roundtrip (h : IsPrimitiveRoot w (2^k)) (a : ℕ → K) (i : Fin (2^k)) :
    (inverse k w (ntt k w a).value).value i = a i :=
  recover h a _ (fun _ hi => ntt_value h _ hi) i

def cyclic (k : ℕ) (a b : ℕ → K) (l : ℕ) :=
  ∑ i ∈ range (2^k), ∑ j ∈ range (2^k),
    if (i+j) % (2^k) = l then a i * b j else 0

theorem pointwise (h : IsPrimitiveRoot w (2^k)) (a b : ℕ → K) (t : ℕ) :
    eval (cyclic k a b) (2^k) (w^t) = eval a (2^k) (w^t) * eval b (2^k) (w^t) := by
  conv_rhs => rw [eval, eval, sum_mul]
  simp only [eval, cyclic, mul_sum, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have eq : w ^ ((i+j) % 2^k) = w ^ (i+j) := by rw [h.eq_orderOf, pow_mod_orderOf]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos k))),
    pow_right_comm w t, eq, ← pow_right_comm w t, pow_add]
  ring

def pad {m : ℕ} (x : Fin m → K) (i : ℕ) := if h : i < m then x ⟨i,h⟩ else 0

/-- Both forward transforms share one power table. -/
def convolve (k : ℕ) (w : K) (a b : ℕ → K) :=
  (table w k).bind fun p =>
  (transform k p a).bind fun x =>
  (transform k p b).bind fun y =>
  (materialize Product fun j : Fin (2^k) => x j * y j).bind fun z =>
  inverse k w (pad z)

theorem convolve_spec (h : IsPrimitiveRoot w (2^k)) (a b : ℕ → K) (l : Fin (2^k)) :
    (convolve k w a b).value l = cyclic k a b l := by
  simp only [convolve, Measured.bind, materialize_exact]
  apply recover h
  intro t ht
  rw [pointwise h]
  simp [pad, ht, transform_value h _ ht]

theorem convolve_cost (k : ℕ) (w : K) (a b : ℕ → K) :
    (convolve k w a b).cost = 2*(2^k-1) + 3*(k*2^k/2) + 2*2^k := by
  have step (p a : ℕ → K) : (transform k p a).cost = k*2^k/2 := by
    rw [← transform_cost k p a, Nat.mul_div_cancel_left _ (by decide)]
  simp only [convolve, Measured.bind, table_cost, step, materialize_exact, inverse, ntt_cost]
  omega

variable {m n : ℕ}

def multiply (k : ℕ) (w : K) (a : Fin m → K) (b : Fin n → K) :=
  convolve k w (pad a) (pad b)

/-- If the ordinary product fits, reduction of the exponent modulo
the transform length leaves all its nonzero terms in place. -/
theorem multiply_spec (h : IsPrimitiveRoot w (2^k)) (room : m+n ≤ 2^k+1)
    (a : Fin m → K) (b : Fin n → K) (l : Fin (2^k)) :
    (multiply k w a b).value l = ∑ i ∈ range (l.val+1), pad a i * pad b (l.val-i) := by
  rw [multiply, convolve_spec h, cyclic]
  have noWrap (i j : ℕ) :
      (if (i+j)%2^k = l.val then pad a i * pad b j else 0) =
      if i+j = l.val then pad a i * pad b j else 0 := by
    by_cases hi : i < m
    · by_cases hj : j < n
      · rw [Nat.mod_eq_of_lt (by omega : i+j < 2^k)]
      · simp [pad, hj]
    · simp [pad, hi]
  simp_rw [noWrap]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega))
  · intro i hi
    simp only [mem_sdiff, mem_range] at hi
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  · intro i hi
    rw [mem_range] at hi
    have eq (j : ℕ) : i+j = l.val ↔ j = l.val-i := by omega
    simp only [eq, sum_ite_eq', ite_eq_left (mem_range.mpr (by omega : l.val-i < 2^k))]

theorem multiply_cost (k : ℕ) (w : K) (a : Fin m → K) (b : Fin n → K) :
    (multiply k w a b).cost = 2*(2^k-1) + 3*(k*2^k/2) + 2*2^k :=
  convolve_cost _ _ _ _

/-- Descend from a supplied larger root by repeated squaring. -/
def descend (w : K) : ℕ → Measured Product K
  | 0 => .pure w
  | d+1 => (descend w d).bind fun v => tick Product (v*v)

theorem descend_spec (w : K) (d : ℕ) :
    (descend w d).value = w^(2^d : ℕ) ∧ (descend w d).cost = d := by
  induction d with
  | zero => simp [descend, Measured.pure]
  | succ d ih => simp [descend, Measured.bind, ih.1, ih.2, pow_succ, pow_mul]

theorem descend_root (h : IsPrimitiveRoot w (2^k)) (le : d ≤ k) :
    IsPrimitiveRoot (descend w (k-d)).value (2^d) := by
  rw [(descend_spec _ _).1]
  exact h.pow (Nat.two_pow_pos _) (by rw [← pow_add, Nat.sub_add_cancel le])

def depth (m n : ℕ) := Nat.clog 2 (m+n-1)

theorem fits : m+n-1 ≤ 2^depth m n := Nat.le_pow_clog (by decide) _

def index (i : Fin (m+n-1)) : Fin (2^depth m n) := ⟨i.val, i.isLt.trans_le fits⟩

/-- Return just the product coefficients using the shortest dyadic
transform that holds the output. Supply a root of sufficient order. -/
def polynomial (k : ℕ) (w : K) (a : Fin m → K) (b : Fin n → K) :=
  let d := depth m n
  (descend w (k-d)).bind fun r =>
    (multiply d r a b).map fun v i => v (index (m := m) (n := n) i)

theorem polynomial_spec (h : IsPrimitiveRoot w (2^k)) (room : m+n-1 ≤ 2^k)
    (a : Fin m → K) (b : Fin n → K) (l : Fin (m+n-1)) :
    (polynomial k w a b).value l = ∑ i ∈ range (l.val+1), pad a i * pad b (l.val-i) := by
  have le : depth m n ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr room
  have len := fits (m := m) (n := n)
  exact multiply_spec (descend_root h le) (by omega) a b (index l)

theorem polynomial_cost (k : ℕ) (w : K) (a : Fin m → K) (b : Fin n → K) :
    let d := depth m n
    (polynomial k w a b).cost = k-d + (2*(2^d-1) + 3*(d*2^d/2) + 2*2^d) := by
  simp only [polynomial, Measured.bind, Measured.map, (descend_spec _ _).2, multiply_cost]

end AlgorithmAnalysis.NumberTransform
