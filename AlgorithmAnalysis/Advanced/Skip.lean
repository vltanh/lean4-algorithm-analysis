module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Data.Nat.Log

/-! Capped skip lists. At each level toss independent fair coins
starting at the rightmost predecessor. Only the query prefix matters
to backwards search. Use the full list for storage. One sentinel is
present at each level. Count actual horizontal and vertical moves. -/
@[expose] public section
namespace AlgorithmAnalysis.Skip
abbrev Coins := ℕ → ℕ → Bool

/-- Promoted count and distance back to the first promoted key (or sentinel). -/
def row (b : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let z := row (fun i => b (i+1)) n
    if b 0 then (z.1+1,0) else (z.1,z.2+1)

def toss : ℕ → (ℕ → ℕ → ℚ) → ℚ
  | 0,f => f 0 0
  | n+1,f => (toss n (fun p _ => f (p+1) 0) + toss n (fun p d => f p (d+1)))/2

theorem mono (n : ℕ) (f g : ℕ → ℕ → ℚ) (h : ∀ p d, f p d ≤ g p d) :
    toss n f ≤ toss n g := by
  induction n generalizing f g with
  | zero => exact h _ _
  | succ n ih =>
    rw [toss,toss]
    exact div_le_div_of_nonneg_right (add_le_add (ih _ _ (fun _ _ => h _ _))
      (ih _ _ (fun _ _ => h _ _))) (by decide)

theorem affine (n : ℕ) (a b c : ℚ) :
    toss n (fun p d => a*p + b*d + c) =
      a*n/2 + b*(1-(1/2)^n) + c := by
  induction n generalizing a b c with
  | zero => simp [toss]
  | succ n ih =>
    rw [toss]
    have e : (fun p _d : ℕ => a*↑(p+1:ℕ) + b*↑(0:ℕ) + c) =
        fun p d : ℕ => a*p + (0:ℚ)*d + (a+c) := by
      funext p d; push_cast; ring
    have z : (fun p d : ℕ => a*p + b*↑(d+1:ℕ) + c) =
        fun p d : ℕ => a*p + b*d + (b+c) := by
      funext p d; push_cast; ring
    rw [e,z,ih,ih,Nat.cast_succ,pow_succ]
    ring

/-- False counts pointer moves, true counts one forward slot per node. -/
def law (storage : Bool) : ℕ → ℕ → (ℕ → ℚ) → ℚ
  | 0,n,f => f (if storage then n+1 else n)
  | k+1,n,f =>
    toss n fun p d =>
      law storage k p (fun c => f (c + (if storage then n+1 else d+1)))

theorem moves (k n a : ℕ) :
    law false k n (fun c => ((c+a:ℕ):ℚ)) ≤
      ((1:ℚ)/2)^k*n + 2*k + a := by
  induction k generalizing n a with
  | zero => simp [law]
  | succ k ih =>
    rw [law]
    let w := ((1:ℚ)/2)^k
    refine (mono _ _ (fun p d => w*p + 1*d + (2*k + 1 + (a:ℚ))) ?_).trans ?_
    · intro p d
      have z := ih p (d+(1+a))
      simp only [Bool.false_eq_true,ite_false,Nat.add_assoc]
      unfold w
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at z
      apply z.trans; exact le_of_eq (by ring)
    · rw [affine,pow_succ]
      unfold w
      push_cast
      linarith [show (0:ℚ) ≤ (1/2)^n by positivity]

theorem links (k n a : ℕ) :
    law true k n (fun c => ((c+a:ℕ):ℚ)) =
      (2-((1:ℚ)/2)^k)*n + k + 1 + a := by
  induction k generalizing n a with
  | zero => simp [law]; ring
  | succ k ih =>
    rw [law]
    have e (p d : ℕ) :
        law true k p (fun c => ((c + (if true then n+1 else d+1) + a:ℕ):ℚ)) =
        (2-((1:ℚ)/2)^k)*p + 0*d + (k+1+(n:ℚ)+1+a) := by
      simp only [ite_true, Nat.add_assoc]
      rw [ih]
      push_cast
      ring
    rw [show _ = toss n (fun p d => (2-((1:ℚ)/2)^k)*p + 0*d + (k+1+(n:ℚ)+1+a)) from
      congrArg (toss n) (funext fun p => funext (e p)),affine,pow_succ]
    push_cast
    ring


def run (b : Coins) : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n =>
    let z := row (b k) n
    run b k z.1 + z.2 + 1

theorem disjoint (b : ℕ → Bool) (n : ℕ) : (row b n).1 + (row b n).2 ≤ n := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    have z := ih (fun i => b (i+1))
    rw [row]
    split <;> dsimp <;> omega

theorem worst (b : Coins) (k n : ℕ) :
    run b k n ≤ n+k ∧ run (fun _ _ => false) k n = n+k := by
  have f (m : ℕ) : row (fun _ => false) m = (0,m) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [row,ih]
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    have p := (ih (row (b k) n).1).1
    have q := (ih 0).2
    have z := disjoint (b k) n
    simp only [run,f]
    omega

theorem capped (n i : ℕ) (hi : i ≤ n) :
    let k := Nat.clog 2 n
    law false k i (fun x => (x:ℚ)) ≤ 2*(k:ℚ)+1 ∧
      law true k n (fun x => (x:ℚ)) ≤ 3*(n:ℚ)+1 := by
  let k := Nat.clog 2 n
  have p : (i:ℚ) ≤ 2^k := by
    exact_mod_cast (hi.trans (Nat.le_pow_clog (by decide : 1 < 2) n))
  have q : k ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h : ((1:ℚ)/2)^k*i ≤ 1 := by
    rw [one_div_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact p
  have u := moves k i 0
  have v := links k n 0
  simp only [Nat.cast_zero,add_zero] at u v
  have r : (k:ℚ) ≤ n := by exact_mod_cast q
  have z : (0:ℚ) ≤ ((1:ℚ)/2)^k*n := by positivity
  change _ ≤ 2*(k:ℚ)+1 ∧ _
  exact ⟨u.trans (by linarith),v.trans_le (by linarith)⟩

/-- Independent fair bit prefixes, with arbitrary unused tails. -/
def fair : ℕ → ((ℕ → Bool) → ℚ) → ℚ
  | 0,g => g (fun _ => false)
  | n+1,g =>
    (fair n (fun b => g (fun i => if i=0 then true else b (i-1))) +
     fair n (fun b => g (fun i => if i=0 then false else b (i-1))))/2

theorem realize (n : ℕ) (f : ℕ → ℕ → ℚ) :
    fair n (fun b => f (row b n).1 (row b n).2) = toss n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [fair,toss,← ih,← ih]
    simp [row]

end AlgorithmAnalysis.Skip
