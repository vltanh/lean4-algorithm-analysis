module
public import AlgorithmAnalysis.DynamicProgramming.KnuthTable
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Optimal search trees

Keys occupy a half-open interval [i,j). A root k leaves subtrees
on [i,k) and [k+1,j). The weight of the current interval accounts
for comparing its keys with the root. Prefix differences satisfy
the quadrangle inequality with equality.
-/

@[expose] public section
namespace AlgorithmAnalysis.Knuth
open MonotoneRows

def First (i j : ℕ) (f : ℕ → ℚ) (k : ℕ) :=
  i ≤ k ∧ k < j ∧ (∀ r, i ≤ r → r < j → f k ≤ f r) ∧
    ∀ r, i ≤ r → r < k → f k < f r

theorem first_of_scan {i j : ℕ} {f : ℕ → ℚ} {z : ℕ × ℚ} (lt : i < j)
    (best : MonotoneRows.First f i (j-1) z) : First i j f z.1 := by
  have r := best.right
  refine ⟨best.left,by omega,?_,?_⟩
  · intro k lo hi
    exact best.value.symm.trans_le (best.least _ lo (by omega))
  · intro k lo earlier
    rw [← best.value]
    exact lt_of_not_ge (fun e => (Nat.not_le.mpr earlier) (best.first _ lo (by omega) e))

def pick (i j : ℕ) (f : ℕ → ℚ) :=
  if i < j then (argmin f i (j-1)).value.1 else i

theorem picks (i j : ℕ) (f : ℕ → ℚ) (lt : i < j) : First i j f (pick i j f) := by
  rw [pick,ite_eq_left lt]
  exact first_of_scan lt (argmin_spec _ (by omega)).1

theorem least (i j : ℕ) (f : ℕ → ℚ) (lt : i < j) : ∃ k, First i j f k :=
  ⟨pick i j f,picks _ _ _ lt⟩

variable (P : ℕ → ℚ)

def weight (i j : ℕ) := P j - P i

theorem regular (pos : Monotone P) : KnuthTable.Regular (weight P) where
  nested := by
    intro a b c d ab _ cd
    exact sub_le_sub (pos cd) (pos ab)
  monge := by intros; unfold weight; linarith

def build (i j : ℕ) : ℚ × ℕ := (KnuthTable.optimum (weight P) i j).swap
def c (i j : ℕ) := (build P i j).1
def root (i j : ℕ) := (build P i j).2
def cost (i j k : ℕ) := P j-P i + (c P i k + c P (k+1) j)

theorem base (i : ℕ) : c P i i = 0 :=
  KnuthTable.base (weight P) i

theorem rule {i j : ℕ} (lt : i < j) :
    First i j (cost P i j) (root P i j) ∧ c P i j = cost P i j (root P i j) :=
  ⟨first_of_scan lt (KnuthTable.rule (weight P) lt),KnuthTable.chosen (weight P) lt⟩

theorem try_root {i j k : ℕ} (a : i ≤ k) (b : k < j) :
    c P i j ≤ P j-P i + (c P i k + c P (k+1) j) :=
  KnuthTable.trial (weight P) a b

theorem split (pos : Monotone P) (a b d : ℕ) (ab : a ≤ b) (bd : b ≤ d) :
    c P a b + c P b d ≤ c P a d :=
  KnuthTable.split (regular P pos) a b d ab bd

theorem quadrangle (pos : Monotone P) (a b j d : ℕ)
    (ab : a ≤ b) (bj : b ≤ j) (jd : j ≤ d) :
    c P a j + c P b d ≤ c P a d + c P b j :=
  KnuthTable.quadrangle (regular P pos) a b j d ab bj jd

theorem right (pos : Monotone P) {a j d : ℕ} (aj : a < j) (jd : j ≤ d) :
    root P a j ≤ root P a d :=
  KnuthTable.right (regular P pos) aj jd

theorem left (pos : Monotone P) {a b d : ℕ} (ab : a ≤ b) (bd : b < d) :
    root P a d ≤ root P b d :=
  KnuthTable.left (regular P pos) ab bd

def lo (i d : ℕ) := root P i (i+d+1)
def hi (i d : ℕ) := root P (i+1) (i+d+2)

theorem bounds (pos : Monotone P) (i d : ℕ) :
    i ≤ lo P i d ∧ lo P i d ≤ root P i (i+d+2) ∧
    root P i (i+d+2) ≤ hi P i d ∧ hi P i d < i+d+2 := by
  simpa only [lo,hi,root,build,Prod.snd_swap,KnuthTable.root,KnuthTable.hi,KnuthTable.lo,
    show i+1+d+1=i+d+2 by omega] using
    KnuthTable.bounds (regular P pos) i d

def narrowed (i d : ℕ) := pick (lo P i d) (hi P i d+1) (cost P i (i+d+2))

theorem optimal (pos : Monotone P) (i d : ℕ) :
    narrowed P i d = root P i (i+d+2) ∧
    cost P i (i+d+2) (narrowed P i d) = c P i (i+d+2) := by
  obtain ⟨_,a,b,_⟩ := bounds P pos i d
  have h := KnuthTable.restricted (regular P pos) i d
  rw [KnuthTable.hi,KnuthTable.lo,KnuthTable.lo,show i+1+d+1=i+d+2 by omega] at h
  have hit : narrowed P i d = root P i (i+d+2) := by
    rw [narrowed,pick,ite_eq_left (by omega),Nat.add_sub_cancel]
    exact congrArg Prod.fst
      ((argmin_spec (cost P i (i+d+2)) (a.trans b)).1.unique h)
  exact ⟨hit,by rw [hit,← (rule P (show i < i+d+2 by omega)).2]⟩

def band (d t : ℕ) := KnuthTable.band (weight P) d t

theorem telescope (pos : Monotone P) (d t : ℕ) :
    band P d t + lo P 0 d = t + lo P t d :=
  KnuthTable.telescope (regular P pos) d t

def trials (n : ℕ) := KnuthTable.trials (weight P) n

theorem quadratic (pos : Monotone P) (n : ℕ) : 2*trials P n + 3*n ≤ 3*n*n + 2 :=
  KnuthTable.quadratic (regular P pos) n

def solve (n : ℕ) := KnuthTable.solve (weight P) n

theorem solve_spec (pos : Monotone P) (n : ℕ) :
    let z := solve P n
    z.value = (root P 0 n,c P 0 n) ∧ z.cost = trials P n ∧
      2*z.cost + 3*n ≤ 3*n*n+2 :=
  KnuthTable.solve_spec (regular P pos) n

end AlgorithmAnalysis.Knuth
