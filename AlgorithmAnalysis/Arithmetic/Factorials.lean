module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Choose.Basic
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

end AlgorithmAnalysis.Factorials
