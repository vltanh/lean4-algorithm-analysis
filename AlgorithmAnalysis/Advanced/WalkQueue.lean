module
public import AlgorithmAnalysis.DataStructures.Leftist
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Repeated extraction of shortest walks

Each successful extraction at a vertex emits an offer for each outgoing
edge occurrence. Once the vertex has accepted its quota, later offers
there can be discarded. The accounting invariant equates the cumulative
numbers of offers at every cost threshold, truncated at the quota.
-/
@[expose] public section
namespace AlgorithmAnalysis.WalkQueue
open Measured Leftist AlgorithmAnalysis.Ordering
variable {V : Type}

abbrev Rows (V : Type) := V → List (V × ℕ)
abbrev Ticket (V : Type) := ℕ ×ₗ V

def offer (v : V) (d : ℕ) : Ticket V := toLex (d,v)
def dst (a : Ticket V) := (ofLex a).2
def price (a : Ticket V) := (ofLex a).1
def emit (g : Rows V) (a : Ticket V) :=
  (g (dst a)).map fun e => offer e.1 (price a + e.2)

inductive Walk (g : Rows V) (s : V) : V → ℕ → Prop
  | start : Walk g s s 0
  | step {x y d w} : Walk g s x d → (y,w) ∈ g x → Walk g s y (d+w)

def feasible (g : Rows V) (s : V) (a : Ticket V) := Walk g s (dst a) (price a)

theorem emit_spec {g : Rows V} {s : V} {a b : Ticket V} (h : feasible g s a)
    (e : b ∈ emit g a) : feasible g s b ∧ price a ≤ price b := by
  obtain ⟨⟨x,w⟩,m,rfl⟩ := List.mem_map.mp e
  exact ⟨.step h m,Nat.le_add_right _ _⟩

variable [LinearOrder V]
def hits (v : V) (xs : List (Ticket V)) := xs.countP fun a => decide (dst a = v)
def below (v : V) (b : ℕ) (xs : List (Ticket V)) :=
  xs.countP fun a => decide (dst a = v ∧ price a ≤ b)

theorem below_le (v : V) (b : ℕ) (xs : List (Ticket V)) : below v b xs ≤ hits v xs := by
  exact List.countP_mono_left (fun _ _ h => decide_eq_true ((of_decide_eq_true h).1))

theorem below_pos (v : V) (b : ℕ) (xs : List (Ticket V)) :
    0 < below v b xs ↔ ∃ a ∈ xs, dst a = v ∧ price a ≤ b := by
  simp [below,List.countP_pos_iff]

theorem below_cons (v : V) (b : ℕ) (a : Ticket V) (xs : List (Ticket V)) :
    below v b (a::xs) = below v b xs + if dst a=v ∧ price a ≤ b then 1 else 0 := by
  simp [below,List.countP_cons]

theorem below_append (v : V) (b : ℕ) (xs ys : List (Ticket V)) :
    below v b (xs ++ ys) = below v b xs + below v b ys := List.countP_append

theorem below_perm (v : V) (b : ℕ) {xs ys : List (Ticket V)} (e : xs.Perm ys) :
    below v b xs = below v b ys := e.countP_eq _

structure State (V : Type) where
  heap : Heap (Ticket V)
  total : V → ℕ
  log : List (Ticket V)

def initial (s : V) : State V :=
  ⟨.node 1 (offer s 0) .empty .empty,fun _ => 0,[]⟩

def skip (u : State V) (q : Heap (Ticket V)) : State V := {u with heap := q}

def push (g : Rows V) (u : State V) (a : Ticket V) (q : Heap (Ticket V)) :=
  (Measured.fold Heap.insert q (emit g a)).map fun h =>
    State.mk h (Function.update u.total (dst a) (u.total (dst a)+1)) (a::u.log)

def run (g : Rows V) (k : ℕ) : ℕ → State V → Measured Compare (List (Ticket V))
  | 0,u => .pure u.log
  | j+1,u => u.heap.extractMin.bind fun
    | none => .pure u.log
    | some (a,q) =>
      if u.total (dst a) < k then (push g u a q).bind (run g k j)
      else run g k j (skip u q)

structure Good (g : Rows V) (s : V) (k : ℕ) (u : State V) : Prop where
  valid : u.heap.Valid
  sizes : ∀ v, hits v u.log = u.total v
  quota : ∀ v, u.total v ≤ k
  paths : ∀ a ∈ u.log ++ u.heap.keys, feasible g s a
  ordered : u.log.Pairwise (fun a b => price b ≤ price a)
  earlier : ∀ a ∈ u.log, ∀ b ∈ u.heap.keys, price a ≤ price b
  balance : ∀ v b,
    min k (below v b (u.log ++ u.heap.keys)) =
      min k (below v b (offer s 0 :: u.log.flatMap (emit g)))

variable {g : Rows V} {s : V} {k : ℕ} {u : State V} {a : Ticket V} {q : Heap (Ticket V)}

theorem initial_spec (g : Rows V) (s : V) (k : ℕ) : Good g s k (initial s) := by
  refine ⟨by simp [initial,Heap.Valid,Heap.rank,Heap.keys],fun _ => rfl,
    fun _ => Nat.zero_le _,?_,.nil,by simp [initial],fun _ _ => rfl⟩
  intro a m
  simp [initial,Heap.keys] at m
  subst a
  exact .start

structure Pop (u : State V) (a : Ticket V) (q : Heap (Ticket V)) : Prop where
  valid : q.Valid
  perm : (a::q.keys).Perm u.heap.keys
  size : q.size+1 = u.heap.size
  least : ∀ b ∈ q.keys, a ≤ b

theorem Pop.mem (p : Pop u a q) : a ∈ u.heap.keys :=
  p.perm.mem_iff.mp List.mem_cons_self

theorem Pop.subset (p : Pop u a q) : q.keys ⊆ u.heap.keys :=
  fun _ h => p.perm.mem_iff.mp (List.mem_cons_of_mem _ h)

theorem Good.skip_spec (h : Good g s k u) (p : Pop u a q) (full : ¬ u.total (dst a) < k) :
    Good g s k (skip u q) := by
  refine ⟨p.valid,h.sizes,h.quota,?_,h.ordered,?_,?_⟩
  · intro t e
    exact h.paths t (List.mem_append.mpr ((List.mem_append.mp e).imp_right (fun m => p.subset m)))
  · exact fun t m b e => h.earlier t m b (p.subset e)
  intro v b
  have z := h.balance v b
  rw [below_append,← below_perm v b p.perm,below_cons] at z
  simp only [skip,below_append]
  rw [← z]
  split
  next m =>
    obtain ⟨rfl,le⟩ := m
    have ge : hits (dst a) u.log ≤ below (dst a) b u.log := by
      refine List.countP_mono_left fun t e yes => ?_
      exact decide_eq_true ⟨of_decide_eq_true yes,(h.earlier t e a p.mem).trans le⟩
    rw [h.sizes] at ge
    omega
  · simp

theorem Good.push_spec (h : Good g s k u) (p : Pop u a q) (openSlot : u.total (dst a) < k) :
    Good g s k (push g u a q).value := by
  obtain ⟨_,valid,perm⟩ := Heap.load_from p.valid (emit g a)
  have ok := h.paths _ (List.mem_append_right _ p.mem)
  have pred : ∀ t ∈ u.log, price t ≤ price a := fun t m => h.earlier _ m _ p.mem
  have later : ∀ t ∈ (push g u a q).value.heap.keys, price a ≤ price t := by
    intro t m
    rcases List.mem_append.mp (perm.mem_iff.mp m) with l|r
    · exact (Prod.Lex.le_iff'.mp (p.least _ l)).1
    · exact (emit_spec ok r).2
  refine ⟨valid,?_,?_,?_,List.pairwise_cons.mpr ⟨pred,h.ordered⟩,?_,?_⟩
  · intro v
    have e := h.sizes v
    unfold hits at e ⊢
    by_cases eq : v=dst a
    · subst v; simp [push,Measured.map,e]
    · simp [push,Measured.map,e,eq,Ne.symm eq]
  · intro v
    by_cases eq : v=dst a
    · subst v; simp [push,Measured.map]; omega
    · simpa [push,Measured.map,eq] using h.quota v
  · intro t m
    rcases List.mem_append.mp m with l|r
    · rcases List.mem_cons.mp l with rfl|w
      · exact ok
      · exact h.paths _ (List.mem_append_left _ w)
    · rcases List.mem_append.mp (perm.mem_iff.mp r) with e|e
      · exact h.paths _ (List.mem_append_right _ (p.subset e))
      · exact (emit_spec ok e).1
  · intro t m b e
    rcases List.mem_cons.mp m with rfl|l
    · exact later _ e
    · exact (pred _ l).trans (later _ e)
  · intro v b
    have z := h.balance v b
    rw [below_append,← below_perm v b p.perm,below_cons,below_cons] at z
    simp only [push,Measured.map,List.flatMap_cons,below_append,below_cons,below_perm v b perm]
    omega

end AlgorithmAnalysis.WalkQueue
