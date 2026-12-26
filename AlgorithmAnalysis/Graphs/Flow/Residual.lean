module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import AlgorithmAnalysis.Core.Tabulate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

@[expose] public section
/-! Directed, antiparallel integral capacities. A skew flow permits cancellation.
The checker recomputes conservation and the original cut from the supplied matrix. -/
namespace AlgorithmAnalysis.Flow
open Finset
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Side (n : ℕ) := Fin n → Bool

def div (f : Mat n) (x : Fin n) := ∑ y, f x y
def cut (c : Mat n) (a : Side n) := ∑ x, ∑ y, if a x && !a y then c x y else 0
def Sep (s t : Fin n) (a : Side n) := a s = true ∧ a t = false
def Feasible (c : Mat n) (s t : Fin n) (f : Mat n) :=
  (∀ x y, f x y = -f y x ∧ f x y ≤ c x y) ∧
  (∀ x, x ≠ s → x ≠ t → div f x = 0)
instance (c : Mat n) (s t : Fin n) (f : Mat n) : Decidable (Feasible c s t f) := by
  unfold Feasible; infer_instance
instance (s t : Fin n) (a : Side n) : Decidable (Sep s t a) := by
  unfold Sep; infer_instance
variable {c f : Mat n} {s t : Fin n} {a : Side n}

theorem across (F : Feasible c s t f) (A : Sep s t a) : div f s = cut f a := by
  let inside (x y : Fin n) := if a x && a y then f x y else 0
  have canc : ∑ x, ∑ y, inside x y = 0 := by
    have e : ∑ x, ∑ y, inside x y = -(∑ x, ∑ y, inside x y) := by
      conv => lhs; rw [sum_comm]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro y _
      change inside y x = -inside x y
      unfold inside
      rw [Bool.and_comm (a y) (a x)]
      split
      · exact (F.1 y x).1
      · simp
    omega
  have ident : ∑ x, (if a x then div f x else 0) = div f s := by
    rw [sum_eq_single s]
    · simp [A.1]
    · intro x _ ne
      by_cases e : x = t
      · simp [e,A.2]
      · simp [F.2 _ ne e]
    · simp
  have eq : div f s = cut f a := by
    conv => rhs; rw [← add_zero (cut f a),← canc]
    rw [← ident]
    unfold cut div
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← sum_add_distrib]
    cases u : a x
    · simp [inside,u]
    · simp only [ite_true]
      apply sum_congr rfl
      intro y _
      cases v : a y <;> simp [inside,u,v]
  exact eq

theorem duality (F : Feasible c s t f) (A : Sep s t a) : div f s ≤ cut c a := by
  rw [across F A]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by split; exact (F.1 x y).2; exact le_rfl

structure Result (n : ℕ) where
  f : Mat n
  side : Side n
def Optimal (c : Mat n) (s t : Fin n) (r : Result n) :=
  Feasible c s t r.f ∧ Sep s t r.side ∧ div r.f s = cut c r.side ∧
  (∀ h, Feasible c s t h → div h s ≤ div r.f s) ∧
  ∀ b, Sep s t b → cut c r.side ≤ cut c b
def check (c : Mat n) (s t : Fin n) (r : Result n) : Bool :=
  decide (Feasible c s t r.f ∧ Sep s t r.side ∧ div r.f s = cut c r.side)
theorem verified {r : Result n} (h : check c s t r) : Optimal c s t r := by
  obtain ⟨F,A,e⟩ := of_decide_eq_true h
  exact ⟨F,A,e,fun _ g => (duality g A).trans_eq e.symm,fun _ b => e.ge.trans (duality F b)⟩

def residual (c f : Mat n) (x : Fin n) := (List.finRange n).filter fun y => f x y < c x y
def answer (c f : Mat n) (s : Fin n) : Result n :=
  let d := (Bucket.bfs (residual c f) [s]).1
  ⟨f, fun i => (d[i]'i.isLt).isSome⟩

@[macro_inline] def push (f : Mat n) (x y : Fin n) (w : ℤ) : Mat n :=
  let a := cache fun i => if i = y then f x i + w else f x i
  let b := cache fun i => if i = x then f y i - w else f y i
  cache fun i => if i = x then a else if i = y then b else f i

/-- Depth-first augmentation in a fixed BFS layering. Exhausted rows stay
exhausted until the next phase. A success retains its current arc. -/
def send (c : Mat n) (t : Fin n) (d : Bucket.Labels n) :
    ℕ → Fin n → ℤ → Mat n → Bucket.Row n → ℤ × Mat n × Bucket.Row n
  | 0, _, _, f, next => (0,f,next)
  | fuel+1, x, limit, f, next => Id.run do
    if x = t then return (limit,f,next)
    let mut q := next
    for y in next x do
      if f x y < c x y && d[y] == (d[x].map (· + 1)) then
        let (w,g,r) := send c t d fuel y (min limit (c x y - f x y)) f q
        q := r
        if 0 < w then return (w,push g x y w,q)
      q := Function.update q x (q x).tail
    return (0,f,q)

/-- Edmonds–Karp takes one shortest augmentation per search. Dinic exhausts
the level graph. Finite guards are separate from the optimality check. -/
def layered (blocking : Bool) (c : Mat n) (s t : Fin n) : Result n := Id.run do
  let mut f : Mat n := fun _ _ => 0
  let top := ∑ x, max 0 (c s x)
  for _ in [:if blocking then n else n*n*n+1] do
    let d := (Bucket.bfs (residual c f) [s]).1
    if d[t].isNone then break
    let mut q := cache (residual c f)
    for _ in [:if blocking then n*n+1 else 1] do
      let (w,g,r) := send c t d n s top f q
      if w = 0 then break
      f := g
      q := r
  return answer c f s

def edmondsKarp := @layered n false
def dinic := @layered n true

/-- Generic preflow with integer labels and arbitrary active-vertex choice. -/
def pushRelabel (c : Mat n) (s t : Fin n) : Result n := Id.run do
  let vs := List.finRange n
  let mut f : Mat n := fun x y =>
    if x = y then 0 else if x = s then c x y else if y = s then -c y x else 0
  let mut h := cache fun x => if x = s then n else 0
  for _ in [:4*(n+1)^4] do
    let some x := vs.find? (fun x => x != s && x != t && div f x < 0) | break
    let ys := residual c f x
    if let some y := ys.find? (fun y => h x == h y + 1) then
      f := push f x y (min (-(div f x)) (c x y - f x y))
    else
      let u := 1 + ys.foldl (fun a y => min a (h y)) (2*n)
      h := cache (Function.update h x u)
  return answer c f s

def solve (alg : Mat n → Fin n → Fin n → Result n) (c : Mat n) (s t : Fin n) :
    Option {r : Result n // Optimal c s t r} :=
  let r := alg c s t
  if h : check c s t r then some ⟨r, verified h⟩ else none

end AlgorithmAnalysis.Flow
