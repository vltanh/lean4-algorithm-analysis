module
public import AlgorithmAnalysis.Graphs.Flow.PrimalDual

/-!
# Minimum cost flow with prescribed balances

Capacities and shipped units are integral. Costs are signed and parallel
edges retain distinct identities. Saturate all negative arcs, then repair
the balances by unit augmentations in the priced residual network.
-/
@[expose] public section
namespace AlgorithmAnalysis.MinCost
open Measured Finset ArcSelect
variable {n m : ℕ}

def Result (G : Network n m) (d : Fin n → ℤ) : Option (Flow m) → Prop
  | none => ¬ ∃ g, Feasible G d g
  | some f => Optimal G d f

def run (G : Network n m) (d : Fin n → ℤ) :
    ℕ → Flow m → Price n → Measured Inspection (Option (Flow m))
  | 0, f, _ => Measured.pure (some f)
  | k+1, f, p =>
    (grow G d f n (initial G d f p)).bind fun
      | none => Measured.pure none
      | some (g,q) => run G d k g q

theorem run_spec {G : Network n m} {d : Fin n → ℤ} {f : Flow m} {p : Price n}
    (zero : ∑ v, d v = 0) (b : Bounded G f) (dual : Dual G f p) {k : ℕ}
    (fuel : excess G d f = k) :
    (run G d k f p).Ensures (k*(n*(2*m))) (Result G d) := by
  induction k generalizing f p with
  | zero => exact ⟨Nat.zero_le _,finished zero b dual fuel⟩
  | succ k ih =>
    rw [run,Nat.succ_mul,add_comm]
    apply (step_spec (d := d) b dual (by omega)).bind
    intro r ok
    cases r with
    | none => exact ⟨Nat.zero_le _,ok⟩
    | some r =>
      obtain ⟨g,q⟩ := r
      obtain ⟨bound,h,eq⟩ := ok
      exact ih bound h (by omega)

/-- Positive balances specify net outflow. -/
def solve (G : Network n m) (d : Fin n → ℤ) :=
  if ∑ v, d v = 0 then
    let f := cache (start G)
    run G d (excess G d f) f (fun _ => 0)
  else Measured.pure none

theorem solve_spec (G : Network n m) (d : Fin n → ℤ) :
    (solve G d).Ensures (excess G d (start G)*(n*(2*m))) (Result G d) := by
  simp only [solve,cache_eq]
  split
  next zero => exact run_spec zero (start_spec G).1 (start_spec G).2 rfl
  next nz =>
    refine ⟨Nat.zero_le _,?_⟩
    rintro ⟨g,ok⟩
    apply nz
    simp_rw [← ok.2]
    exact net_zero _ _

theorem exists_iff (G : Network n m) (d : Fin n → ℤ) :
    (solve G d).value ≠ none ↔ ∃ f, Feasible G d f := by
  have h := (solve_spec G d).2
  cases e : (solve G d).value with
  | none => rw [e] at h; exact iff_of_false (fun e => e rfl) h
  | some f => rw [e] at h; exact iff_of_true (by simp) ⟨_,h.1⟩

def need (s t : Fin n) (k : ℕ) (v : Fin n) : ℤ :=
  (if s = v then (k : ℤ) else 0) - (if t = v then k else 0)

def negative (G : Network n m) := ∑ e, if G.w e < 0 then G.cap e else 0

theorem initial_bound (G : Network n m) (s t : Fin n) (k : ℕ) :
    excess G (need s t k) (start G) ≤ k + negative G := by
  let incoming (v : Fin n) := ∑ e, if G.y e = v then start G e else 0
  have incoming_sum : ∑ v, incoming v = (negative G : ℤ) := by
    unfold incoming
    rw [sum_comm]
    simp [negative,start,Nat.cast_sum,apply_ite]
  have out (v : Fin n) : 0 ≤ ∑ e, if G.x e = v then start G e else 0 :=
    sum_nonneg fun e _ => by split <;> first | exact le_rfl | exact ((start_spec G).1 e).1
  have pos (v : Fin n) : 0 ≤ incoming v :=
    sum_nonneg fun e _ => by split <;> first | exact le_rfl | exact ((start_spec G).1 e).1
  have pt (v : Fin n) :
      ((need s t k v - net G (start G) v).toNat : ℤ) ≤
        (if s = v then (k : ℤ) else 0) + incoming v := by
    unfold net need
    rw [sum_sub_distrib]
    have h := out v
    have h' := pos v
    unfold incoming at h' ⊢
    split_ifs <;> omega
  apply Int.ofNat_le.mp
  unfold excess
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun v _ => pt v)).trans ?_
  rw [sum_add_distrib,incoming_sum]
  simp

def deliver (G : Network n m) (s t : Fin n) (k : ℕ) := solve G (need s t k)

theorem deliver_spec (G : Network n m) (s t : Fin n) (k : ℕ) :
    (deliver G s t k).Ensures ((k + negative G)*(n*(2*m))) (Result G (need s t k)) :=
  (solve_spec _ _).weaken (Nat.mul_le_mul_right _ (initial_bound G s t k)) (fun _ => id)

theorem nonnegative_bound (G : Network n m) (s t : Fin n) (k : ℕ)
    (h : ∀ e, 0 ≤ G.w e) : (deliver G s t k).cost ≤ k*(n*(2*m)) := by
  simpa [negative,not_lt.mpr (h _)] using (deliver_spec G s t k).1

end AlgorithmAnalysis.MinCost
