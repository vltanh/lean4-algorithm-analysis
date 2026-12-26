module
public import AlgorithmAnalysis.Graphs.Rules.Traversal
public import AlgorithmAnalysis.Graphs.Paths.DAG

/-! # Counting arc relaxations

Each visit to a present arc counts once, whether or not its destination improves.
The count excludes computing the order and extracting lists from the matrix.
-/

@[expose] public section
namespace AlgorithmAnalysis.Bounds
open Closure Closure.Scan
variable {n : ℕ}

inductive Relaxation | visit

def pass (g : Input n) (d : Row n) (order : List (Fin n)) :=
  Measured.fold (fun row x => Measured.count Relaxation (update g x) row (arcs g x)) d order

def arcCount (g : Input n) := ((List.finRange n).map fun x => (arcs g x).length).sum

theorem pass_exact (g : Input n) (d : Row n) (order : List (Fin n)) :
    pass g d order = ⟨scan g d order, (order.map fun x => (arcs g x).length).sum⟩ := by
  refine Measured.fold_exact _ (relax g (arcs g)) _ ?_ d order
  intro row x
  rw [Measured.count_exact, relax_eq]

theorem dag_spec {g : Input n} {order : List (Fin n)} (topo : Search.Topo (arcs g) order)
    (s : Fin n) :
    let r := pass g (initial s) order
    r.cost = arcCount g ∧ Exact g (fun y => r.value[y]) s := by
  rw [pass_exact]
  exact ⟨(topo.1.map _).sum_eq, one_pass_exact topo s⟩

def passesFrom (g : Input n) (s : Fin n) : ℕ → Measured Relaxation (Row n)
  | 0 => Measured.pure (initial s)
  | k+1 => (passesFrom g s k).bind fun d => pass g d (List.finRange n)

theorem passes_exact (g : Input n) (s : Fin n) (k : ℕ) :
    passesFrom g s k = ⟨stage g s k, k * arcCount g⟩ := by
  induction k with
  | zero => simp [passesFrom, Measured.pure, stage]
  | succ k ih => simp [passesFrom, Measured.bind, ih, pass_exact, stage, Nat.succ_mul, arcCount]

/-- Independently price each attempted relaxation and each stack removal.
The target unit can be shared with subsequent phases. -/
def pricedSigned (unit : Type) (a b : ℕ) (g : Input n) (s : Fin n) :
    Measured unit (Labels n) :=
  ((passesFrom g s (n-1)).reprice unit a).bind fun d =>
    ((pass g d (List.finRange n)).reprice unit a).bind fun r =>
      let bad := (List.finRange n).filter fun i => r[i] != d[i]
      ((traverse (net g) bad).reprice unit b).map fun seen =>
        cache fun i => if seen[i].isSome then Cost.neg else d[i]

def pops (g : Input n) (s : Fin n) :=
  (changed g s).length + Bucket.visited (net g) (Bucket.dfs (arcs g) (changed g s)).1

theorem pops_le (g : Input n) (s : Fin n) : pops g s ≤ n + arcCount g := by
  have l : (changed g s).length ≤ n := by
    exact List.length_filter_le _ _ |>.trans (by simp)
  have h := (Bucket.work (net g) (changed g s))
  obtain ⟨_, _, _, _, _, _, _, e, le, _⟩ := h
  exact Nat.add_le_add l (e.ge.trans le)

theorem pricedSigned_exact (unit : Type) (a b : ℕ) (g : Input n) (s : Fin n) :
    pricedSigned unit a b g s =
      ⟨bellmanFord g s, a * (n * arcCount g) + b * pops g s⟩ := by
  unfold pricedSigned
  rw [passes_exact]
  simp only [Measured.reprice, Measured.bind, Measured.map, pass_exact]
  have p : (traverse (net g) (changed g s)).cost = pops g s := stack_exact _ _
  change Measured.mk _ (a * ((n-1) * arcCount g) +
    (a * arcCount g + b * (traverse (net g) (changed g s)).cost)) = _
  rw [p, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.succ_mul,
    show (n-1).succ = n from Nat.sub_add_cancel (Nat.zero_lt_of_lt s.isLt)]
  rw [bellmanFord, rounds_eq]
  rfl

theorem pricedSigned_spec (unit : Type) (a b : ℕ) (g : Input n) (s : Fin n) :
    (pricedSigned unit a b g s).Ensures (a * (n * arcCount g) + b * (n + arcCount g))
      (fun d => Exact g d s) := by
  rw [pricedSigned_exact]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left b (pops_le g s)) _, bellmanFord_exact g s⟩

/-- The extra pass compares the last pair of rows. The downstream search
belongs to the queue cost model and incurs no relaxation events. -/
def signed (g : Input n) (s : Fin n) : Measured Relaxation (Labels n) :=
  pricedSigned Relaxation 1 0 g s

theorem signed_spec (g : Input n) (s : Fin n) :
    (signed g s).value = bellmanFord g s ∧ (signed g s).cost = n * arcCount g ∧
      Exact g (signed g s).value s := by
  rw [signed, pricedSigned_exact, one_mul, zero_mul, add_zero]
  exact ⟨rfl, rfl, bellmanFord_exact g s⟩

end AlgorithmAnalysis.Bounds
