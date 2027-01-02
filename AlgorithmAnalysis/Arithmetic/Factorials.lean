module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Nat.Cast.Basic

/-! Binomial queries over any field in which the final factorial is nonzero.
The reverse pass uses one inverse for the entire table. -/
@[expose] public section
namespace AlgorithmAnalysis.Factorials
open Measured
inductive Op | multiply | invert
variable {K : Type} [Field K]

def forward (K : Type) [Field K] : ℕ → Measured Op (Array K × K)
  | 0 => .pure (#[1],1)
  | n+1 => (forward K n).bind fun z =>
    let v := ((n+1 : ℕ) : K)*z.2
    tick Op (z.1.push v,v)

def backward : ℕ → K → Measured Op (Array K)
  | 0,x => .pure #[x]
  | n+1,x => (tick Op (x*((n+1 : ℕ) : K))).bind fun y =>
    (backward n y).map (·.push x)

theorem forward_spec (K : Type) [Field K] (n : ℕ) :
    let z := forward K n
    z.cost = n ∧ z.value.2 = n.factorial ∧ z.value.1.size = n+1 ∧
      ∀ i ≤ n, z.value.1[i]? = some (i.factorial : K) := by
  induction n with
  | zero => simp [forward,Measured.pure]
  | succ n ih =>
    obtain ⟨c,v,s,t⟩ := ih
    simp only [forward,Measured.bind,tick,c,v,Array.size_push,s,Nat.factorial_succ,Nat.cast_mul]
    refine ⟨trivial,trivial,trivial,fun i hi => ?_⟩
    rw [Array.getElem?_push,s]
    split
    · subst i; simp [Nat.factorial_succ]
    · exact t i (by omega)

theorem earlier {n i : ℕ} (h : (n.factorial : K) ≠ 0) (le : i ≤ n) :
    (i.factorial : K) ≠ 0 := by
  obtain ⟨k,e⟩ := Nat.factorial_dvd_factorial le
  intro bad
  apply h
  rw [e,Nat.cast_mul,bad,zero_mul]

theorem backward_spec (n : ℕ) (h : (n.factorial : K) ≠ 0) :
    let z := backward n (n.factorial : K)⁻¹
    z.cost = n ∧ z.value.size = n+1 ∧
      ∀ i ≤ n, z.value[i]? = some (i.factorial : K)⁻¹ := by
  induction n with
  | zero => simp [backward,Measured.pure]
  | succ n ih =>
    obtain ⟨c,s,t⟩ := ih (earlier h (by omega))
    have e : ((n+1).factorial : K)⁻¹ * ((n+1 : ℕ) : K) = (n.factorial : K)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul] at h ⊢
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ (left_ne_zero_of_mul h),mul_one]
    simp only [backward,Measured.bind,tick,Measured.map,e,c,Array.size_push,s]
    refine ⟨Nat.add_comm _ _,trivial,fun i hi => ?_⟩
    rw [Array.getElem?_push,s]
    split
    · subst i; rfl
    · exact t i (by omega)

/-- Invert exactly once. -/
def build (K : Type) [Field K] (n : ℕ) :=
  (forward K n).bind fun z => (tick Op z.2⁻¹).bind fun x =>
    (backward n x).map (z.1,·)

def Valid (t : Array K × Array K) (n : ℕ) :=
  ∀ i ≤ n, t.1[i]? = some (i.factorial : K) ∧ t.2[i]? = some (i.factorial : K)⁻¹

theorem build_spec (n : ℕ) (h : (n.factorial : K) ≠ 0) :
    Valid (build K n).value n ∧ (build K n).cost = 2*n+1 := by
  obtain ⟨c,v,_,t⟩ := forward_spec K n
  obtain ⟨b,_,w⟩ := backward_spec n h
  simp only [build,Measured.bind,tick,Measured.map,v,c,b]
  exact ⟨fun i hi => ⟨t i hi,w i hi⟩,by omega⟩

def choose (t : Array K × Array K) (n k : ℕ) : Measured Op K :=
  if k ≤ n then
    (tick Op (t.1[n]?.getD 0 * t.2[n-k]?.getD 0)).bind fun x =>
      tick Op (x * t.2[k]?.getD 0)
  else .pure 0

theorem choose_spec {N n : ℕ} (h : (N.factorial : K) ≠ 0)
    {t : Array K × Array K} (v : Valid t N) (hn : n ≤ N) (k : ℕ) :
    (choose t n k).value = n.choose k ∧ (choose t n k).cost = if k ≤ n then 2 else 0 := by
  unfold choose
  split
  next le =>
    simp only [Measured.bind,tick,(v n hn).1,(v k (by omega)).2,(v (n-k) (by omega)).2,
      Option.getD_some]
    rw [← Nat.choose_mul_factorial_mul_factorial le,Nat.cast_mul,Nat.cast_mul,
      mul_inv_cancel_right₀ (earlier h (by omega)),mul_inv_cancel_right₀ (earlier h (by omega))]
    exact ⟨rfl,trivial⟩
  next le =>
    simp [Measured.pure,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]

/-- Multiply by an inverse factorial for each letter multiplicity. -/
def divide (t : Array K × Array K) : List ℕ → K → Measured Op K
  | [],a => .pure a
  | m::ms,a => (tick Op (a * t.2[m]?.getD 0)).bind (divide t ms)

theorem divide_spec {N : ℕ} (h : (N.factorial : K) ≠ 0)
    {t : Array K × Array K} (v : Valid t N) (ms : List ℕ) (hn : ms.sum ≤ N) (a : K) :
    (divide t ms a).value = a * (ms.sum.factorial : K)⁻¹ * ms.multinomial ∧
    (divide t ms a).cost = ms.length := by
  induction ms generalizing a with
  | nil =>
    have e : ([] : List ℕ).multinomial = 1 := Multiset.multinomial_zero
    simp [divide,Measured.pure,e]
  | cons m ms ih =>
    rw [List.sum_cons] at hn
    have e := (choose_spec h v hn m).1
    simp only [choose,ite_eq_left (Nat.le_add_right m ms.sum),Measured.bind,tick,
      Nat.add_sub_cancel_left,(v _ hn).1,(v m (by omega)).2,(v ms.sum (by omega)).2,
      Option.getD_some] at e
    simp only [divide,Measured.bind,tick,List.length_cons,List.sum_cons,
      List.multinomial_cons,Nat.cast_mul,← e,(v m (by omega)).2,Option.getD_some]
    rw [(ih (by omega) _).1,(ih (by omega) _).2]
    refine ⟨?_,Nat.add_comm _ _⟩
    simp only [← mul_assoc]
    rw [mul_assoc a _ (↑(m + ms.sum).factorial : K),inv_mul_cancel₀ (earlier h hn),mul_one]
    ac_rfl

/-- Count words with specified letter multiplicities. The input may
contain absent letters. Their zero factorials require no special case. -/
def arrangements (t : Array K × Array K) (ms : List ℕ) :=
  divide t ms (t.1[ms.sum]?.getD 0)

theorem arrangements_spec {N : ℕ} (h : (N.factorial : K) ≠ 0)
    {t : Array K × Array K} (v : Valid t N) (ms : List ℕ) (hn : ms.sum ≤ N) :
    (arrangements t ms).value = (ms.multinomial : K) ∧
    (arrangements t ms).cost = ms.length := by
  unfold arrangements
  rw [(v _ hn).1,Option.getD_some]
  simpa only [mul_inv_cancel₀ (earlier h hn),one_mul] using
    divide_spec h v ms hn (ms.sum.factorial : K)

theorem prime_limit {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (N.factorial : ZMod p) ≠ 0 ↔ N < p := by
  rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial,not_le]

theorem prime_tables {p N : ℕ} [hp : Fact p.Prime] (hn : N < p) :
    let t := build (ZMod p) N
    Valid t.value N ∧ t.cost = 2*N+1 ∧
    (∀ n ≤ N, ∀ k, (choose t.value n k).value = (n.choose k : ZMod p) ∧
      (choose t.value n k).cost = if k ≤ n then 2 else 0) ∧
    (∀ ms : List ℕ, ms.sum ≤ N →
      (arrangements t.value ms).value = (ms.multinomial : ZMod p) ∧
      (arrangements t.value ms).cost = ms.length) := by
  have h := (prime_limit hp.out N).mpr hn
  obtain ⟨v,c⟩ := build_spec _ h
  exact ⟨v,c,fun _ le => choose_spec h v le,arrangements_spec h v⟩

end AlgorithmAnalysis.Factorials
