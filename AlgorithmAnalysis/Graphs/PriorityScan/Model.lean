module
public import AlgorithmAnalysis.RAM.Notation

@[expose] public section

/-! A small expression language for priority updates and an abstract trace.
A trace records the sequential list order, including parallel edges. -/
namespace AlgorithmAnalysis.Engine
open AlgorithmAnalysis.RAM Finset Function
abbrev Keys := ℕ → ℝ
abbrev Parents := ℕ → ℕ

structure Network where
  n : ℕ
  adj : ℕ → List ℕ
  dst : ℕ → ℕ
  wt : ℕ → ℝ
  seed : Keys
  valid : ∀ x, x < n → ∀ i ∈ adj x, dst i < n

def Network.work (G : Network) (X : Finset ℕ) := ∑ x ∈ X, (G.adj x).length
def Network.m (G : Network) := G.work (range G.n)
def Network.edge (G : Network) (x y : ℕ) (w : ℝ) :=
  x < G.n ∧ ∃ i ∈ G.adj x, G.dst i = y ∧ G.wt i = w

inductive Rule
  | src | dst | weight | zero | one
  | plus (a b : Rule)

def Rule.code : Rule → RealExpr
  | .src => "r"⟪"x"⟫ᵣ
  | .dst => "r"⟪"y"⟫ᵣ
  | .weight => "wt"⟪.pred "h"⟫ᵣ
  | .zero => .zero
  | .one => .one
  | .plus a b => a.code +ᵣ b.code

noncomputable def Rule.eval (a b w : ℝ) : Rule → ℝ
  | .src => a
  | .dst => b
  | .weight => w
  | .zero => 0
  | .one => 1
  | .plus e f => e.eval a b w + f.eval a b w

theorem Rule.sound (d : Rule) (s : Memory) :
    d.code.eval s = d.eval (s.realArray "r" (s.nat "x")) (s.realArray "r" (s.nat "y"))
      (s.realArray "wt" (s.nat "h" - 1)) := by
  induction d <;> simp_all [Rule.code,RealExpr.eval,NatExpr.eval,Rule.eval]

def path : Rule := .plus .src .weight
def attach : Rule := .plus .dst .weight

structure Change (x y : ℕ) (w : ℝ) (Y : Finset ℕ) (r : Keys) (p : Parents)
    (s : Keys) (q : Parents) : Prop where
  form : (s = r ∧ q = p) ∨ (y ∈ Y ∧ r y < w ∧ s = update r y w ∧ q = update p y x)
  covers : y ∈ Y → w ≤ s y

inductive Batch (d : Rule) (G : Network) (x : ℕ) (Y : Finset ℕ) :
    List ℕ → Keys → Parents → Keys → Parents → Prop
  | nil {r p} : Batch d G x Y [] r p r p
  | cons {i l r p s q t z}
      (act : Change x (G.dst i) (d.eval (r x) (r (G.dst i)) (G.wt i)) Y r p s q)
      (rest : Batch d G x Y l s q t z) :
      Batch d G x Y (i::l) r p t z

/-- X contains exactly the vertices still in the queue. The two trailing
indices are the last and penultimate extractions, once defined. -/
inductive Trace (d : Rule) (G : Network) : Finset ℕ → Keys → Parents → ℕ → ℕ → Prop
  | start {r p a b} (init : ∀ y < G.n, r y = G.seed y) :
      Trace d G (range G.n) r p a b
  | step {X r p a b x s q} (prev : Trace d G X r p a b) (hx : x ∈ X)
      (best : ∀ y ∈ X, r y ≤ r x)
      (updates : Batch d G x (X.erase x) (G.adj x) r p s q) :
      Trace d G (X.erase x) s q x a

theorem Trace.sub {d G X r p a b} (T : Trace d G X r p a b) : ∀ v ∈ X, v < G.n := by
  induction T with
  | start => exact fun _ h => mem_range.mp h
  | step _ _ _ _ ih => exact fun _ h => ih _ (mem_of_mem_erase h)

end AlgorithmAnalysis.Engine
