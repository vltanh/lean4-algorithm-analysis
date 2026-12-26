module
public import AlgorithmAnalysis.Core.History
public import AlgorithmAnalysis.Core.Minimize
public import Mathlib.Tactic.Ring

/-!
# Optimal parenthesization of a matrix chain

Matrix `i` has dimensions `d i` by `d (i+1)`. A plan records the leaves
in multiplication order and caches its scalar multiplication count.
The cost of finding a plan counts trials of split points, independently
of the scalar multiplication count of the returned plan.
-/

@[expose] public section
namespace AlgorithmAnalysis.MatrixChain
open Measured Minimize Finset

inductive Tree
  | leaf (i : ℕ)
  | join (left right : Tree)
  deriving Repr, DecidableEq

structure Plan where
  tree : Tree
  work : ℕ
  deriving Repr, DecidableEq

def leaf (i : ℕ) : Plan := ⟨.leaf i,0⟩

variable (d : ℕ → ℕ)

def combine (i a b : ℕ) (x y : Plan) : Plan :=
  ⟨.join x.tree y.tree, x.work + y.work + d i * d (i+a) * d (i+a+b)⟩

/-- A legal plan for the `len` consecutive matrices beginning at `i`. -/
inductive Valid : (i len : ℕ) → Plan → Prop
  | atom (i : ℕ) : Valid i 1 (leaf i)
  | split {i a b : ℕ} {x y : Plan} : Valid i a x → Valid (i+a) b y →
      Valid i (a+b) (combine d i a b x y)

variable {d} {i len : ℕ} {z : Plan}

theorem Valid.pos (h : Valid d i len z) : 0 < len := by
  induction h with
  | atom => decide
  | split _ _ left right => omega

theorem Valid.one (h : Valid d i len z) (e : len = 1) : z = leaf i := by
  cases h with
  | atom => rfl
  | split l r => have := l.pos; have := r.pos; omega

theorem Valid.parts (h : Valid d i len z) (e : 1 < len) :
    ∃ a b x y, len = a+b ∧ Valid d i a x ∧ Valid d (i+a) b y ∧ z = combine d i a b x y := by
  cases h with
  | atom => omega
  | split l r => exact ⟨_,_,_,_,rfl,l,r,rfl⟩

variable (d)

theorem exists_plan (i k : ℕ) : ∃ z, Valid d i (k+1) z := by
  induction k with
  | zero => exact ⟨_,.atom _⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨_,.split h (.atom _)⟩

abbrev Row := ℕ → Option Plan

def lookup {k : ℕ} (v : Vector Row k) (i len : ℕ) : Option Plan :=
  (v[len-1]?.getD (fun _ => none)) i

def attempt {k : ℕ} (v : Vector Row k) (i j : ℕ) : Option Plan := do
  let x ← lookup v i (j+1)
  let y ← lookup v (i+(j+1)) (k-j)
  return combine d i (j+1) (k-j) x y

def cell {k : ℕ} (v : Vector Row k) (i : ℕ) : Measured Trial (Option Plan) :=
  if k = 0 then Pure.pure (some (leaf i))
  else run Plan.work (attempt d v i) (List.range k)

/-- Row `k` stores the optimum on every interval of length `k+1`. -/
def step (n k : ℕ) (v : Vector Row k) : Measured Trial Row :=
  (tabulate (fun i : Fin (n-k) => cell d v i.val)).map fun answers i =>
    if h : i < n-k then answers ⟨i,h⟩ else none

def Correct (n k : ℕ) (row : Row) :=
  ∀ i, i+k < n → Optimal Plan.work (Valid d i (k+1)) (row i)

variable {d} {n k : ℕ} {v : Vector Row k}

theorem previous (ok : Entries (Correct d n) v) (i len : ℕ)
    (pos : 0 < len) (before : len ≤ k) (fits : i+len ≤ n) :
    Optimal Plan.work (Valid d i len) (lookup v i len) := by
  have lt : len-1 < k := by omega
  simp only [lookup, Vector.getElem?_eq_getElem lt, Option.getD_some]
  simpa only [Nat.sub_add_cancel pos] using ok (len-1) lt i (by omega)

private theorem feasible (ok : Entries (Correct d n) v) (bound : i+k < n)
    (w : Plan) (found : ∃ j ∈ List.range k, attempt d v i j = some w) :
    Valid d i (k+1) w := by
  obtain ⟨j,hj,eq⟩ := found
  have lt := List.mem_range.mp hj
  obtain ⟨x,hx,y,hy,rfl⟩ : ∃ x, lookup v i (j+1) = some x ∧
      ∃ y, lookup v (i+(j+1)) (k-j) = some y ∧ combine d i (j+1) (k-j) x y = w := by
    cases h : lookup v i (j+1) <;>
      cases g : lookup v (i+(j+1)) (k-j) <;> simp [attempt,h,g] at eq ⊢
    exact eq
  have left := (previous ok i (j+1) (by omega) (by omega) (by omega)).sound _ hx
  have right := (previous ok (i+(j+1)) (k-j) (by omega) (by omega) (by omega)).sound _ hy
  rw [show k+1 = j+1+(k-j) by omega]
  exact .split left right

private theorem dominates (ok : Entries (Correct d n) v) (bound : i+k < n)
    (big : 0 < k) (w : Plan) (hw : Valid d i (k+1) w) :
    ∃ z, (∃ j ∈ List.range k, attempt d v i j = some z) ∧ z.work ≤ w.work := by
  obtain ⟨a,b,x,y,eq,hx,hy,rfl⟩ := hw.parts (by omega)
  have ha := hx.pos
  have hb := hy.pos
  obtain ⟨l,el,le⟩ := (previous ok i a ha (by omega) (by omega)).least _ hx
  obtain ⟨r,er,re⟩ := (previous ok (i+a) b hb (by omega) (by omega)).least _ hy
  refine ⟨combine d i a b l r, ⟨a-1,List.mem_range.mpr (by omega),?_⟩,?_⟩
  · simp [attempt, Nat.sub_add_cancel ha, show k-(a-1) = b by omega, el, er]
  · simp only [combine]
    omega

theorem cell_spec (ok : Entries (Correct d n) v) (bound : i+k < n) :
    (cell d v i).cost = k ∧ Optimal Plan.work (Valid d i (k+1)) (cell d v i).value := by
  unfold cell
  split
  · next h =>
    subst k
    refine ⟨rfl,?_,?_⟩
    · intro y hy
      change some (leaf i) = some y at hy
      cases hy
      exact .atom i
    · intro y hy
      rw [hy.one rfl]
      exact ⟨_,rfl,le_rfl⟩
  · next h =>
    obtain ⟨cost,answer⟩ := run_spec Plan.work (attempt d v i) (List.range k)
    exact ⟨cost.trans List.length_range,
      answer.transfer (feasible ok bound) (dominates ok bound (by omega))⟩

theorem step_spec (ok : Entries (Correct d n) v) :
    (step d n k v).cost = (n-k)*k ∧ Correct d n k (step d n k v).value := by
  simp only [step,Measured.map,tabulate_cost,tabulate_value]
  constructor
  · have c (i : Fin (n-k)) := (cell_spec (i := i.val) ok (by omega)).1
    simp [c]
  · intro i hi
    simp only [show i < n-k by omega,↓reduceDIte]
    exact (cell_spec ok hi).2

/-- Length k+1 gives n-k intervals, each with k possible splits. -/
def trials (n : ℕ) := ∑ k ∈ range n, (n-k)*k

theorem trials_succ (n : ℕ) :
    trials (n+1) = trials n + ∑ k ∈ range (n+1), k := by
  unfold trials
  rw [sum_range_succ, sum_range_succ (fun k => k) n, ← Nat.add_assoc,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro k hk
    have := mem_range.mp hk
    rw [show n+1-k = n-k+1 by omega, Nat.succ_mul]
  · simp

private theorem twice (n : ℕ) : 2 * (∑ k ∈ range (n+1), k) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    ring

theorem trials_exact (n : ℕ) : 6*trials n+n = n^3 := by
  induction n with
  | zero => simp [trials]
  | succ n ih =>
    calc
      6*trials (n+1) + (n+1) =
          (6*trials n+n) + 3*(2 * ∑ k ∈ range (n+1), k) + 1 := by rw [trials_succ]; ring
      _ = (n+1)^3 := by rw [ih,twice]; ring

variable (d)

def solve (n : ℕ) : Measured Trial (Option Plan) :=
  (fun v => lookup v 0 n) <$> fill (step d n) n

theorem solve_spec (n : ℕ) :
    (solve d n).cost = trials n ∧
    Optimal Plan.work (Valid d 0 n) (solve d n).value := by
  obtain ⟨cost,rows⟩ := fill_exact (step d n) (Correct d n) (fun k => (n-k)*k)
    (fun _ _ ok => step_spec ok) n
  refine ⟨cost,?_⟩
  cases n with
  | zero =>
    constructor
    · intro y hy
      change none = some y at hy
      contradiction
    · intro y hy
      have := hy.pos
      omega
  | succ n => exact previous rows _ _ (by omega) le_rfl (by omega)

theorem solve_none (n : ℕ) : (solve d n).value = none ↔ n = 0 := by
  rw [(solve_spec d n).2.none_iff]
  cases n with
  | zero =>
    exact ⟨fun _ => rfl, fun _ ⟨_,h⟩ => (Nat.lt_irrefl _) h.pos⟩
  | succ n => simp [exists_plan d 0 n]

/-- Consecutive dimension pairs describe the input matrices. A list
of length less than two specifies no matrices. -/
def optimize (dims : List ℕ) :=
  let v := dims.toArray
  solve (fun i => v[i]?.getD 0) (v.size - 1)

theorem optimize_spec (dims : List ℕ) :
    let n := dims.length - 1
    6 * (optimize dims).cost + n = n^3 ∧
    Optimal Plan.work (Valid (fun i => dims[i]?.getD 0) 0 n) (optimize dims).value ∧
    ((optimize dims).value = none ↔ n = 0) := by
  simp only [optimize,List.size_toArray,List.getElem?_toArray]
  rw [(solve_spec _ _).1]
  exact ⟨trials_exact _,(solve_spec _ _).2,solve_none _ _⟩

end AlgorithmAnalysis.MatrixChain
