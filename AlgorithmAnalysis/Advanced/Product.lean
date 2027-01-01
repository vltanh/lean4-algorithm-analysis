module
public import AlgorithmAnalysis.Graphs.Traversal.Cost
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! BFS for regular-language constrained walks. Every labeled adjacency
entry induces exactly one product edge per automaton state. -/

@[expose] public section
namespace AlgorithmAnalysis.ProductWalk
open Bucket
variable {V Q α : Type} {n : ℕ} (g : V → List (α × V)) (d : DFA α Q) (s : V)

inductive Trace : V → List α → Prop
  | nil : Trace s []
  | snoc {v w a u} (h : Trace v w) (edge : (a,u) ∈ g v) : Trace u (w ++ [a])

variable (e : (V × Q) ≃ Fin n)
def net : Net n :=
  ⟨fun _ => [], fun i =>
    (g (e.symm i).1).map fun x => e (x.2, d.step (e.symm i).2 x.1)⟩

def bfs := Bounds.traverse (net g d e) [e (s,d.start)]

theorem lift {v : V} {w : List α} (t : Trace g s v w) :
    Walk (net g d e) [e (s,d.start)] (e (v,d.eval w)) w.length := by
  induction t with
  | nil => exact .root (by simp)
  | @snoc v w a u h edge ih =>
    rw [List.length_append, List.length_singleton, DFA.eval_append_singleton]
    apply Walk.one ih
    simp only [net, Equiv.symm_apply_apply, List.mem_map]
    exact ⟨(a,u),by assumption,rfl⟩

theorem project {i : Fin n} {k : ℕ} (t : Walk (net g d e) [e (s,d.start)] i k) :
    ∃ v w, Trace g s v w ∧ w.length = k ∧ e (v,d.eval w) = i := by
  induction t with
  | root h =>
    simp at h
    exact ⟨s,[],.nil,rfl,h.symm⟩
  | zero _ h => simp [net] at h
  | one _ h ih =>
    obtain ⟨v,w,p,rfl,rfl⟩ := ih
    simp only [net,Equiv.symm_apply_apply,List.mem_map] at h
    obtain ⟨⟨a,u⟩,edge,rfl⟩ := h
    exact ⟨u,w ++ [a],.snoc p edge, by simp, by simp⟩

theorem answer (u : V) (k : ℕ) :
    (∃ q ∈ d.accept, ∃ j ≤ k, (bfs g d s e).value[e (u,q)] = some j) ↔
    ∃ w ∈ d.accepts, Trace g s u w ∧ w.length ≤ k := by
  have h := (Bounds.traverse_spec (net g d e) [e (s,d.start)]).2
  constructor
  · rintro ⟨q,a,j,b,l⟩
    obtain ⟨v,w,t,c,z⟩ := project _ _ _ _ (h.1 _ j l)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.injective z)
    exact ⟨w,d.mem_accepts.mpr a,t,c.trans_le b⟩
  · rintro ⟨w,a,t,c⟩
    obtain ⟨j,b,l⟩ := h.2 _ _ (lift _ _ _ _ t)
    exact ⟨_,d.mem_accepts.mp a,j,b.trans c,l⟩

variable [Fintype V] [Fintype Q]

theorem size : n = Fintype.card V * Fintype.card Q ∧
    arcs (net g d e) = Fintype.card Q * ∑ v, (g v).length := by
  constructor
  · simpa using Fintype.card_congr e.symm
  · rw [arcs, ← List.sum_toFinset _ (List.nodup_finRange n)]
    have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
    rw [h, ← Fintype.sum_equiv e (fun x => (g x.1).length) _ (by intro x; simp [degree, net]),
        Fintype.sum_prod_type]
    simp [Finset.mul_sum]

theorem visits :
    visited (net g d e) (bfs g d s e).value ≤ Fintype.card Q * ∑ v, (g v).length ∧
    (bfs g d s e).cost ≤ 1 + 2 * (Fintype.card Q * ∑ v, (g v).length) := by
  have h := Bounds.traverse_reached (net g d e) [e (s,d.start)]
  rw [(size g d e).2] at h
  unfold bfs
  simp only [List.length_singleton] at h
  omega

end AlgorithmAnalysis.ProductWalk

namespace AlgorithmAnalysis.DFACompare
open ProductWalk
variable {P Q α : Type} {n : ℕ} (a : DFA α P) (b : DFA α Q)

def states (w : List α) := (a.eval w, b.eval w)

theorem compress (w : List α) (i j : ℕ) (h : states a b (w.take i) = states a b (w.take j)) :
    states a b (w.take i ++ w.drop j) = states a b w := by
  obtain ⟨u,v⟩ := Prod.mk.inj h
  unfold states
  simp only [DFA.eval, DFA.evalFrom_of_append] at u v ⊢
  rw [u, v, ← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]

theorem short [Fintype P] [Fintype Q] (w : List α) :
    ∃ t, states a b t = states a b w ∧ t.length < Fintype.card P * Fintype.card Q := by
  classical
  have ex : ∃ k, ∃ u, states a b u = states a b w ∧ (u : List α).length = k :=
    ⟨_,w,rfl,rfl⟩
  obtain ⟨t,c,len⟩ := Nat.find_spec ex
  let f := fun i : Fin (t.length+1) => states a b (t.take i.val)
  have mono (i j : Fin (t.length+1)) (e : f i = f j) : j.val ≤ i.val := by
    have h := Nat.find_min' ex (m := (t.take i.val ++ t.drop j.val).length)
      ⟨_,(compress a b t i j e).trans c,rfl⟩
    rw [List.length_append, List.length_take_of_le (by omega), List.length_drop] at h
    omega
  have h := Fintype.card_le_of_injective f
    (fun i j e => Fin.ext (Nat.le_antisymm (mono j i e.symm) (mono i j e)))
  rw [Fintype.card_fin, Fintype.card_prod] at h
  exact ⟨t,c,h⟩

variable (symbols : List α)
def edges (p : P) := symbols.map fun x => (x,a.step p x)

theorem follows (p : P) (w : List α) (h : Trace (edges a symbols) a.start p w) :
    a.eval w = p := by
  induction h with
  | nil => rfl
  | snoc _ edge ih =>
    simp [edges] at edge
    rw [DFA.eval_append_singleton, ih, edge.2]

theorem exists_trace (all : ∀ x, x ∈ symbols) (w : List α) :
    Trace (edges a symbols) a.start (a.eval w) w := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w x ih =>
    rw [DFA.eval_append_singleton]
    exact .snoc ih (List.mem_map.mpr ⟨x,all x,rfl⟩)

variable (e : (P × Q) ≃ Fin n)

theorem distinguish [Fintype P] [Fintype Q] (all : ∀ x, x ∈ symbols) :
    a.accepts ≠ b.accepts ↔ ∃ p q j, j < n ∧
      (bfs (edges a symbols) b a.start e).value[e (p,q)] = some j ∧
      ¬ (p ∈ a.accept ↔ q ∈ b.accept) ∧
      ∃ w, w.length = j ∧ ¬ (w ∈ a.accepts ↔ w ∈ b.accepts) := by
  constructor
  · intro neq
    have ex : ∃ w, ¬ (w ∈ a.accepts ↔ w ∈ b.accepts) := by
      by_contra no
      exact neq (by ext w; exact not_not.mp fun h => no ⟨w,h⟩)
    obtain ⟨w,hw⟩ := ex
    obtain ⟨t,eq,lt⟩ := short a b w
    rw [← (size (edges a symbols) b e).1] at lt
    rw [DFA.mem_accepts, DFA.mem_accepts, ← (Prod.mk.inj eq).1, ← (Prod.mk.inj eq).2] at hw
    have h := (Bounds.traverse_spec (net (edges a symbols) b e) [e (a.start,b.start)]).2
    obtain ⟨j,hj,label⟩ := h.2 _ _ (lift _ _ _ _ (exists_trace a symbols all t))
    refine ⟨_,_,j,hj.trans_lt lt,label,hw,?_⟩
    obtain ⟨v,u,p,c,z⟩ := project _ _ _ _ (h.1 _ j label)
    obtain ⟨hv,hu⟩ := Prod.mk.inj (e.injective z)
    exact ⟨u,c,by rw [DFA.mem_accepts,DFA.mem_accepts,follows a symbols v u p,hv,hu]; exact hw⟩
  · rintro ⟨_,_,_,_,_,_,w,_,bad⟩ same
    exact bad (by rw [same])

end AlgorithmAnalysis.DFACompare
