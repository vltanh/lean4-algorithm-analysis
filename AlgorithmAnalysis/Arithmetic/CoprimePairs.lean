module
public import AlgorithmAnalysis.Arithmetic.DivisorTables

/-!
# Counting coprime pairs by a sieve of multiples

Repeated entries are separate positions. For a divisor `d`, the sum of
frequencies at its multiples counts the eligible positions. Each pair
of these positions receives weight `μ d`. Summing over the common
divisors gives one for coprime pairs and zero otherwise.
-/

@[expose] public section
namespace AlgorithmAnalysis.CoprimePairs
open Finset Measured ArithmeticFunction

inductive Event | sieve | insert | lookup

def frequency (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def histogram (n : ℕ) : List ℕ → Measured Event (Array ℕ)
  | [] => .pure (Array.replicate (n+1) 0)
  | x::xs => (histogram n xs).bind fun a => tick Event (a.setIfInBounds x (frequency a x+1))

def mass (a : Array ℕ) (d : ℕ) : ℕ → Measured Event ℕ
  | 0 => .pure 0
  | k+1 => (mass a d k).bind fun s => tick Event (s + frequency a (d*(k+1)))

def sweep (n : ℕ) (a : Array ℕ) (t : Array DivisorTables.Row) : ℕ → Measured Event ℤ
  | 0 => .pure 0
  | k+1 => (sweep n a t k).bind fun s =>
    (mass a (k+1) (n/(k+1))).map fun m =>
      s + (DivisorTables.entry t (k+1)).mu * ↑(m*(m-1)/2)

def count (n : ℕ) (xs : List ℕ) :=
  ((DivisorTables.build n).reprice Event 1).bind fun t =>
    (histogram n xs).bind fun a => sweep n a t n

/-- Reference scan over ordered positions `i < j`. -/
def pairs : List ℕ → ℕ
  | [] => 0
  | x::xs => (xs.countP fun y => decide (x.Coprime y)) + pairs xs

theorem histogram_spec (n : ℕ) (xs : List ℕ) :
    let z := histogram n xs
    z.value.size = n+1 ∧ z.cost = xs.length ∧
      ∀ i ≤ n, frequency z.value i = xs.count i := by
  induction xs with
  | nil =>
    simp [histogram,Measured.pure,frequency,Array.getElem?_replicate]
    exact fun i h => by rw [ite_eq_left h]; rfl
  | cons x xs ih =>
    obtain ⟨s,c,v⟩ := ih
    simp only [histogram,Measured.bind,tick,c,List.length_cons]
    refine ⟨by simp [s],trivial,fun i h => ?_⟩
    rw [List.count_cons,← v i h]
    by_cases e : x = i
    · subst x
      simp [frequency,s,Nat.lt_succ_of_le h]
    · simp [frequency,e]

def hits (xs : List ℕ) (d : ℕ) := xs.countP fun x => decide (d ∣ x)

theorem positions {n d : ℕ} (hd : 0 < d) (xs : List ℕ)
    (ok : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) :
    (∑ j ∈ Ico 1 (n/d+1), xs.count (d*j)) = hits xs d := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    obtain ⟨hx,xn⟩ := ok x List.mem_cons_self
    have one : (∑ j ∈ Ico 1 (n/d+1), if x = d*j then 1 else 0) =
        if d ∣ x then 1 else 0 := by
      split
      next h =>
        have eq (j : ℕ) : x = d*j ↔ x/d = j :=
          ⟨fun e => by rw [e,Nat.mul_div_cancel_left _ hd],
           fun e => by rw [← e,Nat.mul_div_cancel' h]⟩
        have mem := mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx h) hd,
          Nat.lt_succ_of_le (Nat.div_le_div_right (c := d) xn)⟩
        simp only [eq,sum_ite_eq,ite_eq_left mem]
      next h =>
        apply sum_eq_zero
        exact fun j _ => ite_eq_right fun e => h ⟨j,e⟩
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,one,ih (fun y hy =>
      ok y (List.mem_cons_of_mem _ hy)),hits,List.countP_cons,decide_eq_true_eq]

theorem mass_spec {n d : ℕ} (hd : 0 < d) (xs : List ℕ)
    (ok : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) :
    let z := mass (histogram n xs).value d (n/d)
    z.value = hits xs d ∧ z.cost = n/d := by
  rw [← positions hd xs ok]
  generalize eq : n/d = k
  have le : k ≤ n/d := eq.ge
  clear eq
  induction k with
  | zero => simp [mass,Measured.pure]
  | succ k ih =>
    obtain ⟨v,c⟩ := ih (by omega)
    have h : d*(k+1) ≤ n := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp le
    rw [sum_Ico_succ_top (by omega)]
    simp only [mass,Measured.bind,tick,c,v,(histogram_spec n xs).2.2 _ h,and_self]

theorem kernel (n x y : ℕ) (hx : 0 < x) (xn : x ≤ n) :
    (∑ d ∈ Ico 1 (n+1), if d ∣ x ∧ d ∣ y then moebius d else 0) =
      if x.Coprime y then 1 else 0 := by
  have pos := Nat.gcd_pos_of_pos_left y hx
  have eq : (Ico 1 (n+1)).filter (fun d => d ∣ x ∧ d ∣ y) = (x.gcd y).divisors := by
    ext d
    rw [mem_filter,mem_Ico,Nat.mem_divisors,Nat.dvd_gcd_iff]
    refine ⟨fun h => ⟨h.2,pos.ne'⟩,fun ⟨⟨u,v⟩,_⟩ => ⟨⟨?_,?_⟩,u,v⟩⟩
    · exact Nat.pos_of_dvd_of_pos u hx
    · exact Nat.lt_succ_of_le ((Nat.le_of_dvd hx u).trans xn)
  rw [← sum_filter,eq,← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

theorem contributions {n x : ℕ} (hx : 0 < x) (xn : x ≤ n) (xs : List ℕ) :
    (∑ d ∈ Ico 1 (n+1), if d ∣ x then moebius d * (hits xs d : ℤ) else 0) =
      (xs.countP (fun y => decide (x.Coprime y)) : ℤ) := by
  induction xs with
  | nil => simp [hits]
  | cons y xs ih =>
    have step (d : ℕ) :
        (if d ∣ x then moebius d * (hits (y::xs) d : ℤ) else 0) =
        (if d ∣ x then moebius d * (hits xs d : ℤ) else 0) +
        (if d ∣ x ∧ d ∣ y then moebius d else 0) := by
      by_cases dx : d ∣ x <;> by_cases dy : d ∣ y <;>
        simp [hits,dx,dy,mul_add]
    simp only [step,sum_add_distrib,ih,kernel n x y hx xn,List.countP_cons,
      decide_eq_true_eq,Nat.cast_add]
    split <;> simp_all

theorem sum_spec (n : ℕ) (xs : List ℕ) (ok : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) :
    (∑ d ∈ Ico 1 (n+1), moebius d * ((hits xs d).choose 2 : ℤ)) = pairs xs := by
  induction xs with
  | nil => simp [hits,pairs]
  | cons x xs ih =>
    obtain ⟨hx,xn⟩ := ok x List.mem_cons_self
    have step (d : ℕ) :
        moebius d * ((hits (x::xs) d).choose 2 : ℤ) =
        (if d ∣ x then moebius d * (hits xs d : ℤ) else 0) +
        moebius d * ((hits xs d).choose 2 : ℤ) := by
      by_cases h : d ∣ x <;>
        simp [hits,h,Nat.choose_succ_succ,Nat.choose_one_right,mul_add]
    simp only [step,sum_add_distrib,ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)),
      contributions hx xn,pairs,Nat.cast_add]

theorem count_spec (n : ℕ) (xs : List ℕ) (ok : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) :
    (count n xs).value = (pairs xs : ℤ) ∧
    (count n xs).cost = (DivisorTables.build n).cost + xs.length + ∑ d ∈ Ico 1 (n+1), n/d := by
  let t := (DivisorTables.build n).value
  have step (k : ℕ) (le : k ≤ n) :
      let z := sweep n (histogram n xs).value t k
      z.value = ∑ d ∈ Ico 1 (k+1), moebius d * ((hits xs d).choose 2 : ℤ) ∧
      z.cost = ∑ d ∈ Ico 1 (k+1), n/d := by
    induction k with
    | zero => simp [sweep,Measured.pure]
    | succ k ih =>
      obtain ⟨v,c⟩ := ih (by omega)
      obtain ⟨a,b⟩ := mass_spec (Nat.succ_pos k) xs ok
      have e : DivisorTables.entry t (k+1) = DivisorTables.spec (k+1) :=
        (DivisorTables.build_spec n).1 _ (by omega) le
      rw [sum_Ico_succ_top (a := 1) (b := k+1) (by omega),sum_Ico_succ_top (a := 1) (b := k+1) (by omega)]
      simp only [sweep,Measured.bind,Measured.map,c,v,e,a,b,DivisorTables.spec,
        Nat.choose_two_right,Nat.succ_eq_add_one,and_self]
  obtain ⟨v,c⟩ := step n le_rfl
  simp only [count,Measured.bind,reprice,Nat.one_mul,(histogram_spec n xs).2.1]
  exact ⟨v.trans (sum_spec n xs ok),by rw [c,Nat.add_assoc]⟩

end AlgorithmAnalysis.CoprimePairs
