module
-- RAM semantics adapted from formal-network-science/lean4-nagamochi1992 at
-- 8b0d817a1ef2a510cde1fa489c44a80cf36e13da (Apache-2.0). See NOTICE.
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Max

/-!
# Graph algorithms, costs and certificates

The RAM statements quantify over a fixed program before the graph or memory.
Assignments, skips and guards cost one step each. Other statements count
queue events, matrix instructions or augmentations as indicated. All indices
start at zero. In a cut repair the vertex names give the scan order and the
edge ranks at each vertex start at zero.
-/

@[expose] public section

namespace AlgorithmAnalysis.RAM
@[ext]
structure Memory where
  nat : String → ℕ
  natArray : String → ℕ → ℕ
  real : String → ℝ
  realArray : String → ℕ → ℝ

/-- The expressions whose values are natural numbers. -/
inductive NatExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | succ (e : NatExpr)
  | pred (e : NatExpr)

/-- The value of an expression. -/
def NatExpr.eval (s : Memory) : NatExpr → ℕ
  | zero => 0
  | reg x => s.nat x
  | get a i => s.natArray a (i.eval s)
  | succ e => e.eval s + 1
  | pred e => e.eval s - 1

/-- The expressions whose values are real numbers. -/
inductive RealExpr
  | zero
  | one
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | add (e e' : RealExpr)
  | sub (e e' : RealExpr)
  | mul (e e' : RealExpr)
  | div (e e' : RealExpr)

/-- The value of an expression. -/
noncomputable def RealExpr.eval (s : Memory) : RealExpr → ℝ
  | zero => 0
  | one => 1
  | reg x => s.real x
  | get a i => s.realArray a (i.eval s)
  | add e e' => e.eval s + e'.eval s
  | sub e e' => e.eval s - e'.eval s
  | mul e e' => e.eval s * e'.eval s
  | div e e' => e.eval s / e'.eval s

/-- The tests: comparisons of two numbers. -/
inductive Test
  | natLt (e e' : NatExpr)
  | natEq (e e' : NatExpr)
  | realLt (e e' : RealExpr)

/-- The test succeeds. -/
def Test.Holds (s : Memory) : Test → Prop
  | natLt e e' => e.eval s < e'.eval s
  | natEq e e' => e.eval s = e'.eval s
  | realLt e e' => e.eval s < e'.eval s

/-- The programs. -/
inductive Program
  | skip
  | setNat (x : String) (e : NatExpr)
  | setNatArray (a : String) (i e : NatExpr)
  | setReal (x : String) (e : RealExpr)
  | setRealArray (a : String) (i : NatExpr) (e : RealExpr)
  | seq (P Q : Program)
  | cond (b : Test) (P Q : Program)
  | loop (b : Test) (P : Program)

/-- `Runs P s t s'`: started on the memory `s`, the program `P` halts after `t` steps with the
memory `s'`. Each assignment and each test takes one step. (A program is a fixed finite text, so
that counting the operations inside its expressions would change `t` by a constant factor only.) -/
inductive Runs : Program → Memory → ℕ → Memory → Prop
  | skip (s) : Runs .skip s 1 s
  | setNat (s x e) : Runs (.setNat x e) s 1 { s with nat := Function.update s.nat x (e.eval s) }
  | setNatArray (s a i e) : Runs (.setNatArray a i e) s 1
      { s with
        natArray := Function.update s.natArray a
          (Function.update (s.natArray a) (i.eval s) (e.eval s)) }
  | setReal (s x e) : Runs (.setReal x e) s 1
      { s with real := Function.update s.real x (e.eval s) }
  | setRealArray (s a i e) : Runs (.setRealArray a i e) s 1
      { s with
        realArray := Function.update s.realArray a
          (Function.update (s.realArray a) (i.eval s) (e.eval s)) }
  | seq {P Q s s' s'' t t'} (first : Runs P s t s') (second : Runs Q s' t' s'') :
      Runs (.seq P Q) s (t + t') s''
  | condTrue {b P Q s s' t} (test : b.Holds s) (branch : Runs P s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | condFalse {b P Q s s' t} (test : ¬ b.Holds s) (branch : Runs Q s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | loopTrue {b P s s' s'' t t'} (test : b.Holds s) (body : Runs P s t s')
      (rest : Runs (.loop b P) s' t' s'') : Runs (.loop b P) s (t + t' + 1) s''
  | loopFalse {b P s} (test : ¬ b.Holds s) : Runs (.loop b P) s 1 s
end AlgorithmAnalysis.RAM
namespace AlgorithmAnalysis.FlatArcs
open Finset AlgorithmAnalysis.RAM
open scoped Classical
noncomputable section
abbrev Side := ℕ → Prop
structure Graph where
  n : ℕ
  m : ℕ
  src : ℕ → ℕ
  dst : ℕ → ℕ
  wt : ℕ → ℝ
  valid : ∀ i < m, src i < n ∧ dst i < n
  pos : ∀ i < m, 0 ≤ wt i

namespace Graph
variable (G : Graph)
def flow (P Q : Side) := ∑ i ∈ range G.m, if P (G.src i) ∧ Q (G.dst i) then G.wt i else 0
def cut (c : Side) := G.flow (fun u => ¬c u) c
def row (x y : ℕ) := G.flow (· = x) (· = y)
def Split (c : Side) := ∃ x < G.n, ∃ y < G.n, c x ≠ c y
end Graph
structure Input (G : Graph) (s : Memory) : Prop where
  n : s.nat "n" = G.n
  arcs : s.nat "M" = G.m
  src : ∀ i < G.m, s.natArray "U" i = G.src i
  dst : ∀ i < G.m, s.natArray "V" i = G.dst i
  wt : ∀ i < G.m, s.realArray "wt" i = G.wt i
end
end AlgorithmAnalysis.FlatArcs
namespace AlgorithmAnalysis.SW
open AlgorithmAnalysis.RAM AlgorithmAnalysis.FlatArcs
def marked (s : Memory) : Side := fun i => s.natArray "side" i = 1
end AlgorithmAnalysis.SW
namespace AlgorithmAnalysis.Engine
abbrev Keys := ℕ → ℝ
end AlgorithmAnalysis.Engine
namespace AlgorithmAnalysis.Dijkstra
open Engine AlgorithmAnalysis.FlatArcs AlgorithmAnalysis.RAM
def sources (s : Memory) : Side := fun i => s.natArray "start" i = 1
inductive SignedWalk (F : Graph) (c : Keys) : ℕ → ℕ → ℝ → Prop
  | nil {u : ℕ} (hu : u < F.n) : SignedWalk F c u u 0
  | snoc {u i : ℕ} {L : ℝ} (hi : i < F.m) (p : SignedWalk F c u (F.src i) L) :
    SignedWalk F c u (F.dst i) (L+c i)
end AlgorithmAnalysis.Dijkstra

namespace ApplicationChallenge
open AlgorithmAnalysis.RAM AlgorithmAnalysis.FlatArcs AlgorithmAnalysis.Dijkstra

/-- Shortest walks with any source mask and any compatible signed reweighting. -/
theorem multisource :
    ∃ P : Program, ∀ (G : Graph) (s : Memory), Input G s →
      ∃ k t, Runs P s k t ∧ k ≤ 303*G.m + 265*G.n + 92*(G.n*Nat.log 2 G.n) + 39 ∧
      ∀ c h : ℕ → ℝ, (∀ i < G.m, G.wt i = h (G.src i) + c i - h (G.dst i)) →
        ∀ v < G.n,
        (t.realArray "r" v < t.real "D" ↔ ∃ u L, sources s u ∧ SignedWalk G c u v L) ∧
        (t.realArray "r" v < t.real "D" → ∃ u L, sources s u ∧ SignedWalk G c u v L ∧
          h u + L = t.realArray "r" v + h v) ∧
        ∀ u L, sources s u → SignedWalk G c u v L → t.realArray "r" v + h v ≤ h u + L := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.RAM AlgorithmAnalysis.FlatArcs AlgorithmAnalysis.SW Finset

/-- A minimum cut in the original vertex names under pairwise capacity symmetry. -/
theorem globalCut :
    ∃ P : Program, ∀ (G : Graph) (s : Memory), Input G s → 2 ≤ G.n →
      (∀ x < G.n, ∀ y < G.n, G.row x y = G.row y x) →
      ∃ k t, Runs P s k t ∧
        k ≤ 3*G.n + 4 + ∑ i ∈ range (G.n-1),
          (299*G.m + 255*(i+2) + 10*G.n + 92*((i+2)*Nat.log 2 (i+2)) + 37) ∧
        G.Split (marked t) ∧ t.real "opt" = G.cut (marked t) ∧
        ∀ c, G.Split c → t.real "opt" ≤ G.cut c := by
  sorry

end ApplicationChallenge

/-! ## Maximum-adjacency orders and repair of sparse cuts -/
namespace AlgorithmAnalysis.Repair
open Finset
abbrev Rows := ℕ → Finset ℕ
abbrev Edge := Sigma (fun _ : ℕ => ℕ)
def before (B : Rows) (j i : ℕ) := (B j ∩ range i).card
def simple (n : ℕ) (B : Rows) := ∀ j < n, B j ⊆ range j
structure MA (n : ℕ) (B : Rows) : Prop where
  valid : simple n B
  best : ∀ i j, i < j → j < n → before B j i ≤ (B i).card

def keep (B : Rows) (k : ℕ) : Rows := fun j => (B j).filter fun i => before B j i < k
def edges (n : ℕ) (B : Rows) : Finset Edge := (range n).sigma B
def cross (n : ℕ) (B : Rows) (f : ℕ → Bool) : Finset Edge :=
  (range n).sigma fun j => (B j).filter fun i => f i ≠ f j
def splits (n : ℕ) (f : ℕ → Bool) := ∃ j < n, f j ≠ f 0
def mincut (n k : ℕ) (B : Rows) :=
  (∀ f, splits n f → k ≤ (cross n B f).card) ∧
  ∃ f, splits n f ∧ (cross n B f).card = k

/-- A repair retains the entire prefix, adds only input edges and creates
no spurious small cut. Equality is equality of edge sets. -/
structure Fixes (n k : ℕ) (B A : Rows) : Prop where
  lower : ∀ j < n, keep B k j ⊆ A j
  upper : ∀ j < n, A j ⊆ B j
  exactCut : ∀ f, (cross n A f).card ≤ k → cross n A f = cross n B f
def extra (n k : ℕ) (B A : Rows) := (edges n A \ edges n (keep B k)).card
def cost (n k a : ℕ) := if a ≤ k then n-k-2 else n-k-1
end AlgorithmAnalysis.Repair
namespace AlgorithmAnalysis.Multi
open Finset Repair
abbrev IDs := Finset Repair.Edge
structure Scan (n : ℕ) where
  d : ℕ → ℕ
  src : ℕ → ℕ → ℕ
  valid : ∀ j < n, ∀ r < d j, src j r < j
  sorted : ∀ j < n, ∀ r < d j, ∀ b ≤ r, src j b ≤ src j r
  /-- If j has more than r incoming edges before i, then i does too. -/
  best : ∀ j < n, ∀ r < d j, ∀ i < j, src j r < i → r < d i

variable {n k : ℕ} (G : Scan n)
def graph : IDs := (range n).sigma fun j => range (G.d j)
def pre (k : ℕ) : IDs := (graph G).filter fun e => e.snd < k
def cut (A : IDs) (f : ℕ → Bool) := A.filter fun e => f (G.src e.fst e.snd) ≠ f e.fst
def conn (A : IDs) (k : ℕ) :=
  (∀ f, splits n f → k ≤ (cut G A f).card) ∧ ∃ f, splits n f ∧ (cut G A f).card = k
structure Good (k : ℕ) (A : IDs) : Prop where
  lo : pre G k ⊆ A
  hi : A ⊆ graph G
  liftCut : ∀ f, (cut G A f).card ≤ k → cut G A f = cut G (graph G) f
def cost (n k a : ℕ) := if a ≤ k then n-2 else n-1
end AlgorithmAnalysis.Multi

namespace ApplicationChallenge
open AlgorithmAnalysis.Repair

/-- The next layer suffices. Some simple graph forces its full cost. -/
theorem simpleRepair {n k a : ℕ} (hn : 2 ≤ n) (ha : a ≤ k+1) (an : a < n) :
    (∀ B l, MA n B → mincut n l B → min l (k+1) = a →
      Fixes n k B (keep B (k+1)) ∧ extra n k B (keep B (k+1)) ≤ cost n k a) ∧
    ∃ B, MA n B ∧ mincut n a B ∧ mincut n (min a k) (keep B k) ∧
      ∀ A, Fixes n k B A → extra n k B A = cost n k a := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Multi

/-- Parallel copies have distinct IDs. The worst minimum cost is sharp for every cap. -/
theorem parallelRepair {n k a : ℕ} (hn : 2 ≤ n) (ha : a ≤ k+1) :
    (∀ (G : Scan n) l, conn G (graph G) l → min l (k+1) = a →
      Good G k (pre G (k+1)) ∧ (pre G (k+1) \ pre G k).card ≤ cost n k a) ∧
    ∃ G : Scan n, conn G (graph G) a ∧ ∀ A, Good G k A → cost n k a ≤ (A \ pre G k).card := by
  sorry

end ApplicationChallenge

/-! ## Binary lengths, queue accounting and component order -/
namespace AlgorithmAnalysis.Bucket
open Finset
variable {n : ℕ}
abbrev Row (n : ℕ) := Fin n → List (Fin n)
abbrev Labels (n : ℕ) := Vector (Option ℕ) n
structure Net (n : ℕ) where
  zero : Row n
  one : Row n

variable (G : Net n) (S : List (Fin n))
def degree (x : Fin n) := (G.zero x).length + (G.one x).length
def arcs := ((List.finRange n).map (degree G)).sum

inductive Walk : Fin n → ℕ → Prop
  | root {x} : x ∈ S → Walk x 0
  | zero {x y k} : Walk x k → y ∈ G.zero x → Walk y k
  | one {x y k} : Walk x k → y ∈ G.one x → Walk y (k+1)

def loop : ℕ → ℕ → Labels n → List (Fin n) → List (Fin n) → Labels n × ℕ
  | 0, _, d, _, _ => (d, 0)
  | t+1, k, d, [], b =>
    if b.isEmpty then (d, t+1) else loop t (k+1) d b.reverse []
  | t+1, k, d, x::a, b =>
    if (d[x]'x.isLt).isSome then loop t k d a b
    else loop t k (d.set x (some k) x.isLt) (G.zero x ++ a) ((G.one x).reverse ++ b)

def run := loop G (2 * (S.length + arcs G)) 0 (Vector.replicate n none) S []
def Exact (G : Net n) (S : List (Fin n)) (d : Labels n) :=
  (∀ (x : Fin n) i, (d[x]'x.isLt) = some i → Walk G S x i) ∧
  (∀ x i, Walk G S x i → ∃ j ≤ i, (d[x]'x.isLt) = some j)
def dfs (g : Row n) (S : List (Fin n)) := run ⟨g,fun _ => []⟩ S
def bfs (g : Row n) (S : List (Fin n)) := run ⟨fun _ => [],g⟩ S
/-- Emptying the current bucket reverses the next one. The last indices
count pops, arc visits, reversed entries, level changes and peak queue size. -/
inductive Ledger (G : Net n) :
    ℕ → Labels n → List (Fin n) → List (Fin n) → Labels n → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | stop {k d} : Ledger G k d [] [] d 0 0 0 0 0
  | level {k d b r p e v j m} (h : b ≠ [])
      (q : Ledger G (k+1) d b.reverse [] r p e v j m) :
      Ledger G k d [] b r p e (v+b.length) (j+1) (max b.length m)
  | stale {k} {d : Labels n} {x : Fin n} {a b r p e v j m} (h : (d[x]'x.isLt).isSome = true)
      (q : Ledger G k d a b r p e v j m) :
      Ledger G k d (x::a) b r (p+1) e v j (max (a.length+1+b.length) m)
  | new {k} {d : Labels n} {x : Fin n} {a b r p e v j m} (h : (d[x]'x.isLt) = none)
      (q : Ledger G k (d.set x (some k) x.isLt) (G.zero x ++ a) ((G.one x).reverse ++ b)
        r p e v j m) :
      Ledger G k d (x::a) b r (p+1) (e + degree G x) v j (max (a.length+1+b.length) m)
def visited (G : Net n) (d : Labels n) :=
  ∑ x, if d[x]'x.isLt = none then 0 else degree G x
def allPops (G : Net n) : ℕ := n + ∑ i : Fin n, visited G (run G [i]).1
end AlgorithmAnalysis.Bucket

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket

/-- Exact binary distances, removals, arc visits and bounds on shifts and peak occupancy. -/
theorem traversal {n : ℕ} (G : Net n) (S : List (Fin n)) :
    let d := (run G S).1
    Exact G S d ∧ ∃ p e v j m, Ledger G 0 (Vector.replicate n none) S [] d p e v j m ∧
      p = S.length + e ∧ e = visited G d ∧ e ≤ arcs G ∧
      v ≤ e ∧ j ≤ v ∧ m ≤ p ∧ p+j ≤ 2*(S.length+arcs G) := by
  sorry

end ApplicationChallenge

namespace AlgorithmAnalysis
@[macro_inline] def cache {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  fun i => a[i]'i.isLt
namespace Search
open Bucket
variable {n : ℕ}
inductive Path (a : Row n) (s : Fin n) : Fin n → Prop
  | root : Path a s s
  | step {x y} : Path a s x → y ∈ a x → Path a s y
def reach (a : Row n) (s t : Fin n) := ((dfs a [s]).1[t]'t.isLt).isSome
def traversals (a : Row n) := Vector.ofFn fun i => (dfs a [i]).1
@[macro_inline] def closure (a : Row n) :=
  let t := traversals a
  fun i j : Fin n => ((t[i]'i.isLt)[j]'j.isLt).isSome
@[macro_inline] def past (a : Row n) :=
  let r := closure a
  cache fun y => Finset.univ.filter fun i => r i y
@[macro_inline] def number (a : Row n) :=
  let p := past a
  let l := List.ofFn p
  cache fun x => (n+1)*(p x).card + l.idxOf (p x)
namespace Kahn
def source (a : Row n) (pending : List (Fin n)) (v : Fin n) : Bool :=
  !(pending.any fun u => v ∈ a u)
def peel (a : Row n) : ℕ → List (Fin n) → List (Fin n) × List (Fin n)
  | 0, pending => ([], pending)
  | k + 1, pending =>
    match pending.find? (source a pending) with
    | none => ([], pending)
    | some v =>
      let r := peel a k (pending.erase v)
      (v :: r.1, r.2)
end Kahn
def kahn (a : Row n) := Kahn.peel a n (List.finRange n)
end Search
end AlgorithmAnalysis

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- One key per strongly connected component, monotone along paths. -/
theorem components {n : ℕ} (a : Row n) (x y : Fin n) :
    (number a x = number a y ↔ Path a x y ∧ Path a y x) ∧
    (Path a x y → number a x ≤ number a y) := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- Exact criterion for attaining the worst total number of stack pops. -/
theorem closureCost {n : ℕ} (a : Row n) :
    let G : Net n := ⟨a, fun _ => []⟩
    allPops G ≤ n * (1 + arcs G) ∧
    (allPops G = n * (1 + arcs G) ↔ (∀ x, a x = []) ∨ (∀ i x, Path a i x)) := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Bucket AlgorithmAnalysis.Search

/-- The residual vertices of source deletion are precisely those downstream of a cycle. -/
theorem blocked {n : ℕ} (a : Row n) (v : Fin n) :
    v ∈ (kahn a).2 ↔ ∃ x y, y ∈ a x ∧ Path a y x ∧ Path a x v := by
  sorry

end ApplicationChallenge

/-! ## Signed walks and the matrix program -/
namespace AlgorithmAnalysis.Closure
inductive Cost
  | inf | val (z : ℤ) | neg
  deriving Repr, DecidableEq, Inhabited
open Cost
def better : Cost → Cost → Cost
  | inf, b => b
  | a, inf => a
  | val a, val b => val (min a b)
  | _, _ => neg
def add : Cost → Cost → Cost
  | inf, _ | _, inf => inf
  | val a, val b => val (a+b)
  | _, _ => neg
def le : Cost → ℤ → Prop
  | inf, _ => False
  | neg, _ => True
  | val a, z => a ≤ z
def discount : Cost → Bool
  | inf => false
  | neg => true
  | val z => z < 0
variable {n : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → Cost
abbrev Input (n : ℕ) := Fin n → Fin n → Option ℤ
abbrev Table (n : ℕ) := Vector (Vector Cost n) n
def read (d : Table n) : Matrix n := fun i j => (d[i]'i.isLt)[j]'j.isLt
inductive Walk (g : Input n) : Fin n → Fin n → ℤ → Prop
  | nil (x : Fin n) : Walk g x x 0
  | arc {x y : Fin n} {w : ℤ} (e : g x y = some w) : Walk g x y w
  | join {x p y : Fin n} {a b : ℤ} (u : Walk g x p a) (v : Walk g p y b) : Walk g x y (a+b)
abbrev Labels (n : ℕ) := Fin n → Cost
def arcs (g : Input n) (x : Fin n) : List (Fin n) := (List.finRange n).filter (fun y => (g x y).isSome)
def relax (g : Input n) (a : Bucket.Row n) (r : Vector Cost n) (x : Fin n) : Vector Cost n := Id.run do
  let mut d := r
  for y in a x do
    let w := (g x y).getD 0
    d := d.set y (better (d[y]'y.isLt) (add (d[x]'x.isLt) (val w))) y.isLt
  return d
def seed (s : Fin n) : Labels n := fun x => if x = s then val 0 else inf
def rounds (g : Input n) (b : Labels n) : Vector Cost n := Id.run do
  let a := arcs g
  let mut d := Vector.ofFn b
  for _ in [:n-1] do
    d := (List.finRange n).foldl (relax g a) d
  return d
def bellmanFord (g : Input n) (s : Fin n) : Labels n :=
  let a := arcs g
  let d := rounds g (seed s)
  let r := (List.finRange n).foldl (relax g a) d
  let bad := (List.finRange n).filter fun i => r[i]'i.isLt != d[i]'i.isLt
  let seen := (Bucket.dfs a bad).1
  cache fun i => if (seen[i]'i.isLt).isSome then neg else d[i]'i.isLt
def potential (g : Input n) : Fin n → ℤ :=
  let d := rounds g (fun _ => val 0)
  cache fun i => match d[i]'i.isLt with | inf => 0 | val w => w | neg => 0
def feasible (g : Input n) (h : Fin n → ℤ) :=
  let a := arcs g
  (List.finRange n).all fun x => (a x).all fun y => h y ≤ h x + (g x y).getD 0
end AlgorithmAnalysis.Closure
namespace AlgorithmAnalysis.MatrixRAM
open Closure Closure.Cost
variable {n : ℕ}
abbrev Reg := Fin 4
abbrev Bank := Vector Cost 4
inductive Index | i | j | k
inductive Op
  | input (r : Reg)
  | unit (r : Reg)
  | get (r : Reg) (x y : Index)
  | star (r : Reg)
  | plus (dst a b : Reg)
  | min (dst a b : Reg)
open Op Index
def index (x y p : Fin n) : Index → Fin n
  | i => x | j => y | k => p
def exec (g : Input n) (d : Table n) (x y p : Fin n) (b : Bank) : Op → Bank
  | input r => b.set r ((g x y).elim inf val) r.isLt
  | unit r => b.set r (if x = y then val 0 else inf) r.isLt
  | .get r s t => b.set r ((d.get (index x y p s)).get (index x y p t)) r.isLt
  | .star r => b.set r (if discount (b[r]'r.isLt) then neg else val 0) r.isLt
  | .plus r a z => b.set r (add (b[a]'a.isLt) (b[z]'z.isLt)) r.isLt
  | .min r a z => b.set r (better (b[a]'a.isLt) (b[z]'z.isLt)) r.isLt

def start : List Op := [input 0,unit 1,.min 0 1 0]
def code : List Op := [get 0 i j,get 1 i k,get 2 k k,get 3 k j,star 2,plus 1 1 2,
                        plus 1 1 3,.min 0 0 1]
def eval (g : Input n) (d : Table n) (p : Option (Fin n)) (b : Bank) (x y : Fin n) :=
  let ops := if p.isSome then code else start
  (ops.foldl (exec g d x y (p.getD x)) b)[0]'(by decide)

/-- One store, with two additional events for the column guard and increment.
A for-loop wrapper charges its initialization and final guard separately. -/
abbrev Page (n : ℕ) := Table n × ℕ
def write (d : Table n) (x y : Fin n) (v : Cost) := d.set x ((d[x]'x.isLt).set y v y.isLt) x.isLt
def sweep (v : Matrix n) (len : ℕ) (a : Page n) (x : Fin n) : Page n :=
  let r := (List.finRange n).foldl (fun (u : Page n) y =>
    (write u.1 x y (v x y),u.2+len+3)) a
  (r.1,r.2+4)
def fill (v : Matrix n) (len : ℕ) (a : Page n) : Page n :=
  let r := (List.finRange n).foldl (sweep v len) a
  (r.1,r.2+2)
structure State (n : ℕ) where
  src : Table n
  dst : Table n
  ticks : ℕ
def pass (g : Input n) (b : Bank) (a : State n) (p : Fin n) : State n :=
  let r := fill (eval g a.src (some p) b) code.length (a.dst,a.ticks)
  ⟨r.1,a.src,r.2+3⟩
def program (g : Input n) (b : Bank) (u v : Table n) : Page n :=
  let w := fill (eval g v none b) start.length (u,0)
  let r := (List.finRange n).foldl (pass g b) ⟨w.1,v,w.2⟩
  (r.src,r.ticks+2)
end AlgorithmAnalysis.MatrixRAM

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure AlgorithmAnalysis.MatrixRAM

/-- The program computes all integer threshold tests from arbitrary scratch pages. -/
theorem matrixTime {n : ℕ} (g : Input n) (b : Bank) (u v : Table n) :
    (program g b u v).2 = 11*n^3 + 10*n^2 + 9*n + 4 ∧ ∀ x y z,
      le (read (program g b u v).1 x y) z ↔ ∃ w ≤ z, Walk g x y w := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure AlgorithmAnalysis.MatrixRAM

/-- Bellman–Ford agrees with the matrix program and detects every affected destination. -/
theorem signedPaths {n : ℕ} (g : Input n) (s y : Fin n) (b : Bank) (u v : Table n) :
    bellmanFord g s y = read (program g b u v).1 s y ∧
    (bellmanFord g s y = Cost.neg ↔
      ∃ p a d c, Walk g s p a ∧ Walk g p p c ∧ c < 0 ∧ Walk g p y d) := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Closure

/-- The computed potential is feasible exactly when all closed walks are nonnegative. -/
theorem johnsonPotential {n : ℕ} (g : Input n) :
    feasible g (potential g) ↔ ∀ p c, Walk g p p c → 0 ≤ c := by
  sorry

end ApplicationChallenge

/-! ## Spanning forests -/
namespace AlgorithmAnalysis
structure EdgeArray (n m : ℕ) where
  x : Fin m → Fin n
  y : Fin m → Fin n
  w : Fin m → ℤ
end AlgorithmAnalysis
namespace AlgorithmAnalysis.Forest
open Finset
variable {n m : ℕ}
abbrev Lab (n : ℕ) := Fin n → Fin n
def rank (f : Lab n) := (univ.image f).card
variable (G : AlgorithmAnalysis.EdgeArray n m)
@[macro_inline] def merge (f : Lab n) (e : Fin m) : Lab n :=
  cache fun i => if f i = f (G.y e) then f (G.x e) else f i
def scan : List (Fin m) → Lab n → Lab n × List (Fin m)
  | [], f => (f,[])
  | e::l, f =>
    if f (G.x e) = f (G.y e) then scan l f
    else let r := scan l (merge G f e); (r.1,e::r.2)

def Covers (l : List (Fin m)) (f : Lab n) := ∀ e ∈ l, f (G.x e) = f (G.y e)
variable {G}
def heavy (G : AlgorithmAnalysis.EdgeArray n m) (z : ℤ) (l : List (Fin m)) :=
  (l.filter fun e => z < G.w e).length
def ordered (G : AlgorithmAnalysis.EdgeArray n m) :=
  (List.finRange m).mergeSort (fun i j => decide (G.w i ≤ G.w j))
def kruskal (G : AlgorithmAnalysis.EdgeArray n m) := (scan G (ordered G) id).2
def Spans (G : AlgorithmAnalysis.EdgeArray n m) (l : List (Fin m)) := Covers G (List.finRange m) (scan G l id).1
def Spanning (G : AlgorithmAnalysis.EdgeArray n m) (l : List (Fin m)) :=
  Spans G l ∧ l.length + rank (scan G l id).1 = n
def total (G : AlgorithmAnalysis.EdgeArray n m) (f : ℤ → ℤ) (l : List (Fin m)) := (l.map (f ∘ G.w)).sum
end AlgorithmAnalysis.Forest

namespace ApplicationChallenge
open AlgorithmAnalysis.Forest

/-- Threshold dominance against spanning lists and simultaneous monotone optimality. -/
theorem kruskal {n m : ℕ} (G : AlgorithmAnalysis.EdgeArray n m) :
    Spanning G (kruskal G) ∧
    (∀ q, Spans G q → ∀ z, heavy G z (kruskal G) ≤ heavy G z q) ∧
    ∀ q, Spanning G q → ∀ f : ℤ → ℤ, Monotone f → total G f (kruskal G) ≤ total G f q := by
  sorry

end ApplicationChallenge

/-! ## Maximum flow and minimum cut -/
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
structure Result (n : ℕ) where
  f : Mat n
  side : Side n
def Optimal (c : Mat n) (s t : Fin n) (r : Result n) :=
  Feasible c s t r.f ∧ Sep s t r.side ∧ div r.f s = cut c r.side ∧
  (∀ h, Feasible c s t h → div h s ≤ div r.f s) ∧
  ∀ b, Sep s t b → cut c r.side ≤ cut c b
def residual (c f : Mat n) (x : Fin n) := (List.finRange n).filter fun y => f x y < c x y
def answer (c f : Mat n) (s : Fin n) : Result n :=
  let d := (Bucket.bfs (residual c f) [s]).1
  ⟨f, fun i => (d[i]'i.isLt).isSome⟩

@[macro_inline] def push (f : Mat n) (x y : Fin n) (w : ℤ) : Mat n :=
  let a := cache fun i => if i = y then f x i + w else f x i
  let b := cache fun i => if i = x then f y i - w else f y i
  cache fun i => if i = x then a else if i = y then b else f i
open Bucket
abbrev Dist (n : ℕ) := Fin n → ℕ
def levels (c f : Mat n) (s : Fin n) : Labels n := (bfs (residual c f) [s]).1
def dist (c f : Mat n) (s : Fin n) : Dist n :=
  let l := levels c f s
  fun x => (l[x]'x.isLt).getD n
def predV (c f : Mat n) (d : Dist n) (x : Fin n) (k : ℕ) :=
  ((List.finRange n).find? fun i => d i = k ∧ f i x < c i x).getD x
def route (c f : Mat n) (d : Dist n) : ℕ → Fin n → ℤ → ℤ × Mat n
  | 0, _, limit => (limit,f)
  | k+1, x, limit =>
    let y := predV c f d x k
    let (a,r) := route c f d k y (min limit (c y x - f y x))
    (a,push r y x a)
def support (c : Mat n) :=
  (univ : Finset (Fin n × Fin n)).filter fun e => e.1 ≠ e.2 ∧ 0 < c e.1 e.2 + c e.2 e.1
def active (c : Mat n) (s t : Fin n) := (support c).filter fun e => e.1 ≠ t ∧ e.2 ≠ s
def limit (c : Mat n) (s t : Fin n) := (active c s t).card * ((n+1)/2)
def points (c f : Mat n) (d : Dist n) (i j : Fin n) :=
  d i / 2 + if d i < d j + d i % 2 ∧ f i j = c i j then 1 else 0
def score (c f : Mat n) (s t : Fin n) (d : Dist n) := ∑ e ∈ active c s t, points c f d e.1 e.2
def delta (c f : Mat n) (s : Fin n) := cut c (fun i => i == s) - div f s + 1
@[macro_inline] def advance (c f : Mat n) (s t : Fin n) : Mat n :=
  let d := Vector.ofFn (dist c f s)
  (route c f (fun i => d[i]'i.isLt) (d[t]'t.isLt) t (delta c f s)).2
def search (c : Mat n) (s t : Fin n) : ℕ → Mat n → Result n × ℕ
  | 0, f => (answer c f s,0)
  | fuel+1, f =>
    if dist c f s t < n then
      let a := search c s t fuel (advance c f s t)
      (a.1,a.2+1)
    else (answer c f s,0)
def budget (c : Mat n) (s t : Fin n) :=
  let zero : Mat n := fun _ _ => 0
  let d := levels c zero s
  limit c s t - score c zero s t (fun x => (d[x]'x.isLt).getD n)
def shortestFlow (c : Mat n) (s t : Fin n) := search c s t (budget c s t) (fun _ _ => 0)
end AlgorithmAnalysis.Flow

namespace ApplicationChallenge
open AlgorithmAnalysis.Flow

/-- The augmentation counter is bounded by both the cut value and the remaining potential. -/
theorem shortestAugmentations {n : ℕ} (c : Mat n) (s t : Fin n)
    (nonneg : ∀ i j, 0 ≤ c i j) (st : s ≠ t) :
    let r := shortestFlow c s t
    Optimal c s t r.1 ∧ r.2 ≤ min (budget c s t) (cut c r.1.side).toNat := by
  sorry

end ApplicationChallenge

/-! ## Matching and cover certificates -/
namespace AlgorithmAnalysis.Matching
open Finset
variable {n : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev SetV (n : ℕ) := Finset (Fin n)
def touch (v : Fin n) (e : Fin n × Fin n) : ℕ :=
  (if v = e.1 then 1 else 0) + if v = e.2 then 1 else 0
def Valid (g : Graph n) (m : Edges n) :=
  (∀ e ∈ m, g e.1 e.2 = true) ∧ ∀ v, ∑ e ∈ m, touch v e ≤ 1
def incident (u : SetV n) (e : Fin n × Fin n) := ∑ v ∈ u, touch v e
def internal (u : SetV n) (e : Fin n × Fin n) : ℕ :=
  if e.1 ∈ u ∧ e.2 ∈ u then 1 else 0
def charge (b : List (SetV n)) (e : Fin n × Fin n) :=
  (b.map (fun u => internal u e)).sum
def price (b : List (SetV n)) := (b.map (fun u => u.card / 2)).sum
def Covers (g : Graph n) (u : SetV n) (b : List (SetV n)) :=
  ∀ x y, x ≠ y → g x y = true → 1 ≤ incident u (x,y) + charge b (x,y)
variable {g : Graph n} {m : Edges n}
def Cover (g : Graph n) (u : SetV n) :=
  ∀ x y, x ≠ y → g x y = true → x ∈ u ∨ y ∈ u

def pack (g : Graph n) : List (Fin n × Fin n) → Edges n × SetV n
  | [] => (∅, ∅)
  | (x, y) :: es =>
    let (m, u) := pack g es
    if x ≠ y ∧ g x y = true ∧ x ∉ u ∧ y ∉ u then
      (insert (x, y) m, insert x (insert y u))
    else (m, u)

def greedy (g : Graph n) :=
  let vs := List.finRange n
  pack g (vs.flatMap fun x => vs.map (x, ·))

def endpoints (m : Edges n) := m.image Prod.fst ∪ m.image Prod.snd
end AlgorithmAnalysis.Matching

namespace ApplicationChallenge
open AlgorithmAnalysis.Matching

/-- A cover and a list of possibly overlapping sets bound every matching. -/
theorem matchingBound {n : ℕ} (g : Graph n) (m : Edges n) (u : SetV n) (b : List (SetV n))
    (hm : Valid g m) (hc : Covers g u b) : m.card ≤ u.card + price b := by
  sorry

end ApplicationChallenge

namespace ApplicationChallenge
open AlgorithmAnalysis.Matching

/-- A maximal matching and a vertex cover with simultaneous approximation guarantees. -/
theorem greedyPair {n : ℕ} (g : Graph n) :
    let m := (greedy g).1
    let u := (greedy g).2
    Valid g m ∧ u = endpoints m ∧ Cover g u ∧ u.card = 2 * m.card ∧
      (∀ r, Valid g r → r.card ≤ 2 * m.card) ∧
      (∀ s, Cover g s → u.card ≤ 2 * s.card) := by
  sorry

end ApplicationChallenge

namespace AlgorithmAnalysis

/-- A return value and a count in the event unit chosen by the caller. -/
structure Measured (unit : Type) (α : Type) where
  value : α
  cost : Nat
  deriving Repr

namespace Measured
variable {u α β σ : Type}

/-- Transform the result without charging an event. -/
def map (f : α → β) (x : Measured u α) : Measured u β := ⟨f x.value, x.cost⟩

def bind (x : Measured u α) (f : α → Measured u β) : Measured u β :=
  let y := f x.value
  ⟨y.value, x.cost + y.cost⟩

def pure (a : α) : Measured u α := ⟨a, 0⟩

def fold (step : σ → α → Measured u σ) (s : σ) : List α → Measured u σ
  | [] => pure s
  | a :: l => (step s a).bind fun t => fold step t l

end Measured
end AlgorithmAnalysis

namespace ApplicationChallenge
open AlgorithmAnalysis AlgorithmAnalysis.Measured

/-- A potential argument for a sequence of measured updates. -/
theorem amortized {u σ α : Type} (step : σ → α → Measured u σ) (next : σ → α → σ)
    (inv : σ → Prop) (potential : σ → Nat) (charge : α → Nat)
    (localStep : ∀ s a, inv s →
      (step s a).value = next s a ∧ inv (next s a) ∧
      (step s a).cost + potential (next s a) ≤ potential s + charge a)
    (s : σ) (hs : inv s) (l : List α) :
    (fold step s l).value = l.foldl next s ∧ inv (fold step s l).value ∧
    (fold step s l).cost + potential (fold step s l).value ≤
      potential s + (l.map charge).sum := by
  sorry

end ApplicationChallenge
