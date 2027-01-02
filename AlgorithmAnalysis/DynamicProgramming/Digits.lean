module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Digit DP for any deterministic automaton. Fixed-width strings retain
leading zeros. A started flag, if required, belongs to the state. -/
@[expose] public section
namespace AlgorithmAnalysis.Digits
open Measured

structure Machine (q : ℕ) where
  next : Fin q → ℕ → Fin q
  final : Fin q → Bool

variable {q : ℕ}
abbrev Word := List ℕ
abbrev Row (q : ℕ) := Vector (ℕ × ℕ) q
inductive Work | transition

/-- Explicit enumeration for the independent specification. -/
def words (b : ℕ) : ℕ → List Word
  | 0 => [[]]
  | k+1 => (List.range b).flatMap fun d => (words b k).map (d::·)

def within : Word → Word → Bool
  | [],_ => true
  | _::_,[] => false
  | d::w,e::u => if d=e then within w u else decide (d<e)

def accept (m : Machine q) (s : Fin q) (w : Word) :=
  if m.final (w.foldl m.next s) then 1 else 0

def brute (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :=
  let ws := words b u.length
  ((ws.map (accept m s)).sum,
    (ws.map (fun w => if within w u then accept m s w else 0)).sum)

def collect (m : Machine q) (s : Fin q) (e : ℕ) (v : Row q) :
    List ℕ → ℕ × ℕ
  | [] => (0,0)
  | d::ds =>
    let p := v[m.next s d]
    let r := collect m s e v ds
    (p.1+r.1,(if d=e then p.2 else if d<e then p.1 else 0)+r.2)

def table (m : Machine q) (b : ℕ) : Word → Measured Work (Row q)
  | [] => .pure (Vector.ofFn fun s => let k := accept m s []; (k,k))
  | e::u => (table m b u).bind fun v =>
    let ds := List.range b
    ⟨Vector.ofFn (fun s => collect m s e v ds),q*ds.length⟩

private theorem collect_spec (m : Machine q) (b : ℕ) (s : Fin q) (u : Word)
    (v : Row q) (h : ∀ i : Fin q, v[i] = brute m b i u) (e : ℕ) (ds : List ℕ) :
    let ws := ds.flatMap fun d => (words b u.length).map (d::·)
    collect m s e v ds = ((ws.map (accept m s)).sum,
      (ws.map (fun w => if within w (e::u) then accept m s w else 0)).sum) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have a : ∀ w, accept m s (d::w) = accept m (m.next s d) w := fun _ => rfl
    simp only [collect,ih,h,brute,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,a,within]
    by_cases eq : d=e
    · simp [eq]
    · by_cases lt : d<e <;> simp [eq,lt]

theorem table_spec (m : Machine q) (b : ℕ) (u : Word) :
    (table m b u).cost = u.length * (q*b) ∧
    ∀ i : Fin q, (table m b u).value[i] = brute m b i u := by
  induction u with
  | nil =>
    simp [table,Measured.pure,brute,words,within]
  | cons e u ih =>
    obtain ⟨c,v⟩ := ih
    simp only [table,Measured.bind,c,List.length_range,List.length_cons,Nat.succ_mul]
    refine ⟨trivial,fun s => ?_⟩
    simpa [brute,words] using collect_spec m b s u _ v e (List.range b)

def count (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :=
  (table m b u).map (fun v => v[s].2)

theorem count_spec (m : Machine q) (b : ℕ) (s : Fin q) (u : Word) :
    (count m b s u).value = ((words b u.length).map
      (fun w => if within w u then accept m s w else 0)).sum ∧
    (count m b s u).cost = u.length * (q*b) := by
  obtain ⟨c,v⟩ := table_spec m b u
  simp [count,Measured.map,c,v,brute]

end AlgorithmAnalysis.Digits
