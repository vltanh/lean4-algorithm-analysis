module
public import AlgorithmAnalysis.Advanced.WalkQueue
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Work bound for a repeated-extraction priority queue

The reserve counts emissions available from unused vertex quotas.
Accepting a ticket transfers work from the reserve to the heap. Each
extraction decreases the sum of the two by one.
-/
@[expose] public section
namespace AlgorithmAnalysis.WalkQueue
open Measured Leftist Finset
variable {V : Type} [LinearOrder V]

structure Complete (g : Rows V) (s : V) (k : ℕ) (xs : List (Ticket V)) : Prop where
  quota : ∀ v, hits v xs ≤ k
  paths : ∀ a ∈ xs, feasible g s a
  ordered : xs.Pairwise (fun a b => price b ≤ price a)
  balance : ∀ v b, below v b xs = min k (below v b (offer s 0 :: xs.flatMap (emit g)))

variable {g : Rows V} {s : V} {k : ℕ} {u : State V} {a : Ticket V} {q : Heap (Ticket V)}

theorem Good.finish (h : Good g s k u) (e : u.heap = .empty) : Complete g s k u.log := by
  have cap (v : V) : hits v u.log ≤ k := (h.sizes v).trans_le (h.quota v)
  refine ⟨cap,fun a m => h.paths _ (List.mem_append_left _ m),h.ordered,fun v b => ?_⟩
  have l := (below_le v b u.log).trans (cap v)
  simpa [e,Heap.keys,min_eq_right l] using h.balance v b

variable [Fintype V]

def edges (g : Rows V) := ∑ v, (g v).length
def reserve (g : Rows V) (k : ℕ) (u : State V) :=
  ∑ v, (k-u.total v)*(g v).length

omit [LinearOrder V] in
theorem initial_reserve (g : Rows V) (s : V) (k : ℕ) :
    reserve g k (initial s) = k*edges g := by
  simp [initial,reserve,edges,Finset.mul_sum]

theorem release (g : Rows V) (h : u.total (dst a) < k) (q : Heap (Ticket V)) :
    reserve g k (push g u a q).value + (emit g a).length = reserve g k u := by
  unfold reserve
  rw [← add_sum_erase _ _ (mem_univ (dst a)),← add_sum_erase _ (fun v =>
    (k-u.total v)*(g v).length) (mem_univ (dst a))]
  have eq : ∀ v ∈ univ.erase (dst a), (push g u a q).value.total v = u.total v := by
    intro v m
    simp [push,Measured.map,(mem_erase.mp m).1]
  have e := sum_congr (s₂ := univ.erase (dst a)) rfl
    (fun v m => congrArg (fun t => (k-t)*(g v).length) (eq v m))
  rw [e]
  simp only [push,Measured.map,Function.update_self,emit,List.length_map]
  rw [show k-u.total (dst a) = k-(u.total (dst a)+1)+1 by omega,Nat.succ_mul]
  omega

omit [Fintype V] in
theorem size_push (g : Rows V) (u : State V) (a : Ticket V) (valid : q.Valid) :
    (push g u a q).value.heap.size = q.size + (emit g a).length := by
  have := (Heap.load_from valid (emit g a)).2.2.length_eq
  simpa only [push,Measured.map,Heap.keys_length,List.length_append] using this

theorem Good.run_spec (h : Good g s k u) {j C : ℕ}
    (fuel : u.heap.size + reserve g k u ≤ j) (cap : j ≤ C) :
    (run g k j u).Ensures ((2*j + reserve g k u) * Nat.log 2 (C+1)) (Complete g s k) := by
  induction j generalizing u with
  | zero =>
    have eq : u.heap = .empty := by
      cases e : u.heap with
      | empty => rfl
      | node => rw [e,Heap.size] at fuel; omega
    exact ⟨Nat.zero_le _,h.finish eq⟩
  | succ j ih =>
    obtain ⟨c,d⟩ := Heap.extractMin_spec h.valid
    have b := c.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right
      (by omega : u.heap.size+1 ≤ C+1)))
    rw [run]
    simp only [Measured.bind,Ensures]
    cases e : u.heap.extractMin.value with
    | none =>
      rw [e] at d
      have eq : u.heap = .empty := d
      refine ⟨?_,h.finish eq⟩
      simp [eq,Heap.extractMin,Measured.pure]
    | some v =>
      obtain ⟨a,q⟩ := v
      rw [e] at d
      obtain ⟨valid,perm,size,least⟩ := d
      have p : Pop u a q := ⟨valid,perm,size,least⟩
      dsimp only
      split
      next free =>
        have r := release g free q
        have sz := size_push g u a valid
        obtain ⟨cost,ok⟩ := ih (h.push_spec p free) (by omega) (by omega)
        have load : (push g u a q).cost ≤ (emit g a).length * Nat.log 2 (C+1) :=
          (Heap.load_from valid (emit g a)).1.trans
            (Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega)))
        dsimp only
        refine ⟨?_,ok⟩
        refine (Nat.add_le_add b (Nat.add_le_add load cost)).trans ?_
        rw [← Nat.add_mul,← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      next full =>
        have f : (skip u q).heap.size + reserve g k (skip u q) ≤ j := by
          change q.size + reserve g k u ≤ j
          omega
        obtain ⟨cost,ok⟩ := ih (h.skip_spec p full) f (by omega)
        refine ⟨(Nat.add_le_add b cost).trans ?_,ok⟩
        rw [← Nat.add_mul]
        change (2+(2*j+reserve g k u))*_ ≤ _
        exact Nat.mul_le_mul_right _ (by omega)

def solve (g : Rows V) (s : V) (k : ℕ) :=
  run g k (1+k*edges g) (initial s)

def bound (k m : ℕ) := (2+3*k*m) * Nat.log 2 (2+k*m)

theorem solve_spec (g : Rows V) (s : V) (k : ℕ) :
    (solve g s k).Ensures (bound k (edges g)) (Complete g s k) := by
  have h := (initial_spec g s k).run_spec (j := 1+k*edges g) (C := 1+k*edges g)
    (by rw [initial_reserve]; exact le_rfl) le_rfl
  rw [initial_reserve,show 1+k*edges g+1 = 2+k*edges g by omega] at h
  rw [bound,Nat.mul_assoc,show 2+3*(k*edges g) = 2*(1+k*edges g)+k*edges g by omega]
  exact h

end AlgorithmAnalysis.WalkQueue
