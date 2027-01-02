module
public import AlgorithmAnalysis.Arithmetic.LinearSieve
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Divisor counts, totients and Möbius values in one forward pass

Use the least factor `p` to read the row for `m = x / p`. When `p`
divides `m`, the divisor count is affine in the exponent of `p`,
so extrapolate from `m` and `m / p`. No exponents need to be stored.
-/

@[expose] public section
namespace AlgorithmAnalysis.DivisorTables
open Finset Measured ArithmeticFunction

structure Row where
  totient : ℕ
  mu : ℤ
  divisors : ℕ
  deriving Repr, BEq, Inhabited

def spec (x : ℕ) : Row := ⟨x.totient, moebius x, #x.divisors⟩

def entry (a : Array Row) (x : ℕ) := a[x]?.getD default

def extend (p m : ℕ) (a : Array Row) : Row :=
  let t := entry a m
  if p ∣ m then
    ⟨p*t.totient,0,2*t.divisors - (entry a (m/p)).divisors⟩
  else
    ⟨(p-1)*t.totient,-t.mu,2*t.divisors⟩

theorem repeated {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (d : p ∣ m) :
    #(p*m).divisors = 2 * #m.divisors - #(m/p).divisors := by
  obtain ⟨u,e⟩ := d
  obtain ⟨k,q,hq,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show u ≠ 0 by rintro rfl; simp at e; omega) p hp.ne_one
  have cop := hp.coprime_iff_not_dvd.mpr hq
  have rule (j : ℕ) : #(p^j*q).divisors = (j+1) * #q.divisors := by
    rw [← sigma_zero_apply,isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left j),
      sigma_zero_apply_prime_pow hp,sigma_zero_apply]
  rw [e,Nat.mul_div_cancel_left _ hp.pos,← Nat.mul_assoc p (p^k),← pow_succ',
    ← Nat.mul_assoc p (p^(k+1)),← pow_succ',rule,rule,rule]
  simp only [Nat.succ_mul]
  omega

theorem extend_spec {p m : ℕ} (hp : p.Prime) (hm : 0 < m) {a : Array Row}
    (good : ∀ j, 1 ≤ j → j ≤ m → entry a j = spec j) :
    extend p m a = spec (p*m) := by
  unfold extend
  rw [good m hm le_rfl]
  split
  next d =>
    have ns : ¬Squarefree (p*m) := by
      intro h
      exact hp.prime.not_isUnit (h p (mul_dvd_mul_left p d))
    rw [good _ (Nat.div_pos (Nat.le_of_dvd hm d) hp.pos) (Nat.div_le_self _ _)]
    simp only [spec,Nat.totient_mul_of_dvd d,moebius_eq_zero_of_not_squarefree ns,
      repeated hp hm d]
  next d =>
    have cop := hp.coprime_iff_not_dvd.mpr d
    have card : #(p*m).divisors = 2 * #m.divisors := by
      have e := sigma_zero_apply_prime_pow (i := 1) hp
      rw [pow_one] at e
      rw [← sigma_zero_apply,isMultiplicative_sigma.map_mul_of_coprime cop,e,sigma_zero_apply]
    simp [spec,Nat.totient_mul_of_prime_of_not_dvd hp d,card,
      isMultiplicative_moebius.map_mul_of_coprime cop, moebius_apply_prime hp]

inductive Event | sieve | row

def fill (f : Sieve.Store) : ℕ → Measured Event (Array Row)
  | 0 => .pure #[default]
  | n+1 =>
    (fill f n).bind fun a =>
      if n = 0 then tick Event (a.push ⟨1,1,1⟩)
      else
        let p := Sieve.read f 0 (n+1)
        tick Event (a.push (extend p ((n+1)/p) a))

theorem fill_spec (n : ℕ) (f : Sieve.Store)
    (ok : ∀ i, 2 ≤ i → i ≤ n → Sieve.read f 0 i = i.minFac) :
    let z := fill f n
    z.cost = n ∧ z.value.size = n+1 ∧
    ∀ i, 1 ≤ i → i ≤ n → entry z.value i = spec i := by
  induction n with
  | zero => simp [fill,Measured.pure]
  | succ n ih =>
    obtain ⟨cost,sz,good⟩ := ih (fun i h b => ok i h (by omega))
    have e : fill f (n+1) = ⟨(fill f n).value.push (spec (n+1)),n+1⟩ := by
      rw [fill]
      simp only [Measured.bind,cost]
      split
      next h => subst n; simp [spec,tick]
      next h =>
        have le : 2 ≤ n+1 := by omega
        rw [ok _ le le_rfl]
        have earlier := LinearSieve.earlier le
        unfold LinearSieve.parent at earlier
        have positive := Nat.div_pos (Nat.minFac_le (by omega : 0 < n+1))
          (Nat.minFac_pos _)
        have eq := extend_spec (Nat.minFac_prime (by omega : n+1 ≠ 1)) positive
          (a := (fill f n).value) (fun j h b => good j h (by omega))
        rw [Nat.mul_div_cancel' (Nat.minFac_dvd _)] at eq
        rw [eq]
        rfl
    rw [e]
    refine ⟨rfl,by simp [sz],fun i hi hn => ?_⟩
    dsimp only [entry]
    rw [Array.getElem?_push,sz]
    split
    next he => subst i; rfl
    · exact good i hi (by omega)

/-- Count the prime classifications and loop guards of Euler's sieve,
then one event for each positive row. -/
def build (n : ℕ) :=
  ((LinearSieve.build n).reprice Event 1).bind fun s => fill s.factors n

theorem build_spec (n : ℕ) :
    let z := build n
    (∀ i, 1 ≤ i → i ≤ n → entry z.value i = spec i) ∧
    z.cost = 2*(n-1) + #{i ∈ Icc 2 n | ¬ i.Prime} + n ∧ z.cost ≤ 4*n := by
  obtain ⟨h,_,_,c,b⟩ := LinearSieve.build_spec n
  obtain ⟨r,_,v⟩ := fill_spec n _ h
  simp only [build,reprice,Measured.bind,Nat.one_mul,r,c]
  exact ⟨v,trivial,by omega⟩

end AlgorithmAnalysis.DivisorTables
