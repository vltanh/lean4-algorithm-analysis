module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dense subset, superset and Walsh transforms
A table has one integer at each binary leaf. All intermediate tables are
materialized. A charged butterfly produces both entries of a sibling pair.
-/

@[expose] public section
namespace AlgorithmAnalysis.Mask
open Measured

inductive Table : Nat → Type
  | cell (v : ℤ) : Table 0
  | node {n} (l r : Table n) : Table (n+1)
  deriving Repr
open Table
variable {n : Nat}
abbrev Bits := Nat → Bool

def entry : {n : Nat} → Table n → Bits → ℤ
  | 0, cell v, _ => v
  | _+1, node l r, i => entry (if i 0 then r else l) (fun j => i (j+1))

theorem ext {x y : Table n} (h : ∀ i, entry x i = entry y i) : x = y := by
  induction x with
  | cell a =>
    cases y
    exact congrArg cell (h (fun _ => false))
  | node a b ha hb =>
    cases y
    congr 1
    · apply ha
      intro i
      exact h (fun | 0 => false | j+1 => i j)
    · apply hb
      intro i
      exact h (fun | 0 => true | j+1 => i j)

def zip (f : ℤ → ℤ → ℤ) : {n : Nat} → Table n → Table n → Table n
  | 0, cell x, cell y => cell (f x y)
  | _+1, node a b, node c d => node (zip f a c) (zip f b d)

@[simp] theorem entry_zip (f : ℤ → ℤ → ℤ) (x y : Table n) (i : Bits) :
    entry (zip f x y) i = f (entry x i) (entry y i) := by
  induction x generalizing i with
  | cell => cases y; rfl
  | node a b ha hb => cases y; simp only [entry, zip]; split <;> [apply hb; apply ha]


inductive Kind | sub | sup | xor
inductive Event | butterfly | product | normalization

def stage (k : Kind) (inv : Bool) (a b : Table n) : Table (n+1) :=
  match k,inv with
  | .sub,false => node a (zip (· + ·) a b)
  | .sub,true => node a (zip (· - ·) b a)
  | .sup,false => node (zip (· + ·) a b) b
  | .sup,true => node (zip (· - ·) a b) b
  | .xor,_ => node (zip (· + ·) a b) (zip (· - ·) a b)

def transform (k : Kind) (inv : Bool) : {n : Nat} → Table n → Measured Event (Table n)
  | 0, cell v => .pure (cell v)
  | n+1, node a b =>
    (transform k inv a).bind fun x =>
      (transform k inv b).bind fun y => ⟨stage k inv x y, 2^n⟩

theorem butterflies (k : Kind) (inv : Bool) (x : Table n) :
    2 * (transform k inv x).cost = n * 2^n := by
  induction x with
  | cell => rfl
  | @node n a b ha hb =>
    simp only [transform,Measured.bind,Nat.mul_add,ha,hb,Nat.pow_succ]
    ring

def tr (k : Kind) (i : Bool) (x : Table n) := (transform k i x).value

@[simp] theorem tr_node (k : Kind) (i : Bool) (a b : Table n) :
    tr k i (node a b) = stage k i (tr k i a) (tr k i b) := rfl

@[simp] theorem tr_cell (k : Kind) (i : Bool) (a : ℤ) :
    tr k i (cell a) = cell a := rfl

/-- Independent query recursion. At a free coordinate take both branches.
At a fixed coordinate take only the prescribed child. -/
def sumMasks (supersets : Bool) : {n : Nat} → Table n → Bits → ℤ
  | 0, cell v, _ => v
  | _+1, node a b, i =>
    let j := fun t => i (t+1)
    if i 0 == supersets then sumMasks supersets (if supersets then b else a) j
    else sumMasks supersets a j + sumMasks supersets b j

theorem zeta (s : Bool) (x : Table n) (i : Bits) :
    entry (tr (if s then .sup else .sub) false x) i = sumMasks s x i := by
  induction x generalizing i with
  | cell => rfl
  | node a b ha hb =>
    cases s <;> simp at ha hb <;> cases h : i 0 <;> simp [stage,entry,h,sumMasks,ha,hb]

theorem linear (k : Kind) (inv : Bool) (x y : Table n) :
    tr k inv (zip (· + ·) x y) = zip (· + ·) (tr k inv x) (tr k inv y) := by
  induction x with
  | cell => cases y; rfl
  | node a b ha hb =>
    cases y
    simp only [zip,tr_node,ha,hb]
    cases k <;> cases inv <;> simp only [stage,zip] <;>
      congr 1 <;> apply ext <;> intro j <;> simp only [entry_zip] <;> ring

theorem difference (k : Kind) (inv : Bool) (x y : Table n) :
    tr k inv (zip (· - ·) x y) = zip (· - ·) (tr k inv x) (tr k inv y) := by
  induction x with
  | cell => cases y; rfl
  | node a b ha hb =>
    cases y
    simp only [zip,tr_node,ha,hb]
    cases k <;> cases inv <;> simp only [stage,zip] <;>
      congr 1 <;> apply ext <;> intro j <;> simp only [entry_zip] <;> ring

def factor : Kind → ℤ
  | .xor => 2
  | _ => 1

theorem inversion (k : Kind) (x : Table n) (i : Bits) :
    entry (tr k true (tr k false x)) i = factor k ^ n * entry x i := by
  induction x generalizing i with
  | cell => simp [entry]
  | node a b ha hb =>
    cases k <;> cases h : i 0 <;>
      simp only [tr_node,stage,linear,difference,entry,h,Bool.false_eq_true,ite_false,ite_true,
        entry_zip,ha,hb,pow_succ,factor] <;> ring

/-- Quadratic reference definition by the truth table of the leading
output bit. The four recursive products cover all ordered input pairs. -/
def direct (k : Kind) : {n : Nat} → Table n → Table n → Table n
  | 0, cell a, cell b => cell (a*b)
  | _+1, node a b, node c d =>
    let p := direct k a c
    let q := direct k a d
    let r := direct k b c
    let s := direct k b d
    match k with
    | .sub => node p (zip (· + ·) (zip (· + ·) q r) s)
    | .sup => node (zip (· + ·) (zip (· + ·) p q) r) s
    | .xor => node (zip (· + ·) p s) (zip (· + ·) q r)

theorem diagonal (k : Kind) (x y : Table n) :
    tr k false (direct k x y) = zip (· * ·) (tr k false x) (tr k false y) := by
  induction x with
  | cell => cases y; rfl
  | node a b ha hb =>
    cases y
    cases k <;> simp only [direct,tr_node,stage,linear,ha,hb,zip] <;>
      congr 1 <;> apply ext <;> intro j <;> simp only [entry_zip] <;> ring

/-- For XOR, output coefficients retain the common factor 2^n. -/
def convolution (k : Kind) (x y : Table n) : Measured Event (Table n) :=
  (transform k false x).bind fun a =>
    (transform k false y).bind fun b =>
      (pay Event (2^n)).bind fun _ => transform k true (zip (· * ·) a b)

theorem convolution_spec (k : Kind) (x y : Table n) (i : Bits) :
    entry (convolution k x y).value i = factor k ^ n * entry (direct k x y) i := by
  change entry (tr k true (zip (· * ·) (tr k false x) (tr k false y))) i = _
  rw [← diagonal, inversion]

theorem convolution_cost (k : Kind) (x y : Table n) :
    2 * (convolution k x y).cost = (3*n+2)*2^n := by
  have p := butterflies k false x
  have q := butterflies k false y
  have r := butterflies k true (zip (· * ·) (transform k false x).value (transform k false y).value)
  simp only [convolution,Measured.bind,pay,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

def normalized (x y : Table n) : Measured Event (Table n) :=
  (convolution .xor x y).bind fun z =>
    ⟨zip (fun v _ => v / (2^n)) z z, 2^n⟩

theorem normalized_spec (x y : Table n) :
    (normalized x y).value = direct .xor x y := by
  apply ext
  intro i
  simp only [normalized,Measured.bind,entry_zip,convolution_spec,factor]
  exact Int.mul_ediv_cancel_left _ (by positivity)

theorem normalized_cost (x y : Table n) :
    2 * (normalized x y).cost = (3*n+4)*2^n := by
  have h := convolution_cost .xor x y
  simp only [normalized,Measured.bind,Nat.add_mul,Nat.mul_add] at *
  omega

end AlgorithmAnalysis.Mask
