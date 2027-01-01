module
public import AlgorithmAnalysis.Graphs.Traversal.Rank

@[expose] public section

/-! # Topological sorting by source deletion

Kahn's algorithm emits the first remaining vertex of indegree zero. This
list implementation tests for incoming arcs afresh at each step. When the
algorithm stalls, the residual graph consists exactly of vertices reachable
from a directed cycle. -/

namespace AlgorithmAnalysis.Search

open Bucket

variable {n : ℕ} {a : Row n} {x y z : Fin n}

namespace Kahn

/-- Test for a source in the subgraph induced by the pending list. -/
def source (a : Row n) (pending : List (Fin n)) (v : Fin n) : Bool :=
  !(pending.any fun u => v ∈ a u)

/-- The first output lists vertices in emission order. The second contains
the vertices still pending when no source remains. -/
def peel (a : Row n) : ℕ → List (Fin n) → List (Fin n) × List (Fin n)
  | 0, pending => ([], pending)
  | k + 1, pending =>
    match pending.find? (source a pending) with
    | none => ([], pending)
    | some v =>
      let r := peel a k (pending.erase v)
      (v :: r.1, r.2)

/-- Each emitted vertex has all its predecessors earlier in the output.
Every residual vertex has a residual predecessor. -/
structure Spec (a : Row n) (pending out rest : List (Fin n)) : Prop where
  perm : (out ++ rest).Perm pending
  before : ∀ v ∈ out, ∀ u ∈ pending, v ∈ a u → u ∈ out ∧ out.idxOf u < out.idxOf v
  stuck : ∀ v ∈ rest, ∃ u ∈ rest, v ∈ a u

theorem peel_spec (a : Row n) {pending : List (Fin n)} {k : ℕ}
    (nd : pending.Nodup) (fuel : pending.length ≤ k) :
    Spec a pending (peel a k pending).1 (peel a k pending).2 := by
  induction k generalizing pending with
  | zero =>
    have e : pending = [] := List.length_eq_zero_iff.mp (by omega)
    subst pending
    exact ⟨.refl _, by simp [peel], by simp [peel]⟩
  | succ k ih =>
    rw [peel]
    split
    next h =>
      refine ⟨.refl _, by simp, ?_⟩
      intro v hv
      simpa [source] using List.find?_eq_none.mp h v hv
    next v h =>
      have hv := List.mem_of_find?_eq_some h
      have src : ∀ u ∈ pending, v ∉ a u := by simpa [source] using List.find?_some h
      have b : (pending.erase v).length ≤ k := by
        rw [List.length_erase_of_mem hv]
        omega
      obtain ⟨perm, before, stuck⟩ := ih (nd.erase v) b
      refine ⟨(perm.cons v).trans (List.perm_cons_erase hv).symm, ?_, stuck⟩
      intro y hy x hx edge
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (src x hx edge).elim
      have hyv := (nd.mem_erase_iff.mp (perm.mem_iff.mp (List.mem_append_left _ hy))).1
      simp only [List.idxOf_cons_ne _ hyv.symm]
      by_cases hxv : x = v
      · subst x
        simp
      · obtain ⟨mem, lt⟩ := before y hy x (nd.mem_erase_iff.mpr ⟨hxv, hx⟩) edge
        exact ⟨List.mem_cons_of_mem _ mem, by
          rw [List.idxOf_cons_ne _ (Ne.symm hxv)]
          exact Nat.succ_lt_succ lt⟩

end Kahn

/-- Kahn's topological sort, breaking ties by vertex index. -/
def kahn (a : Row n) := Kahn.peel a n (List.finRange n)

theorem kahn_spec (a : Row n) :
    Kahn.Spec a (List.finRange n) (kahn a).1 (kahn a).2 :=
  Kahn.peel_spec a (List.nodup_finRange n) (by simp)

namespace Kahn.Spec

variable {out rest : List (Fin n)}

theorem earlier (s : Spec a (List.finRange n) out rest) (p : Path a x y) (h : y ∈ out) :
    x ∈ out ∧ out.idxOf x ≤ out.idxOf y := by
  induction p with
  | root => exact ⟨h, le_rfl⟩
  | step _ e ih =>
    obtain ⟨mem, lt⟩ := s.before _ h _ (List.mem_finRange _) e
    exact ⟨(ih mem).1, (ih mem).2.trans lt.le⟩

/-- A vertex remains blocked precisely when a directed cycle can reach it.
The vertex itself need not lie on the cycle. -/
theorem blocked (s : Spec a (List.finRange n) out rest) (v : Fin n) :
    v ∈ rest ↔ ∃ x y, y ∈ a x ∧ Path a y x ∧ Path a x v := by
  constructor
  · intro h
    let t := rest.toFinset.filter fun i => reach a i v
    have mem (i : Fin n) : i ∈ t ↔ i ∈ rest ∧ Path a i v := by
      simp [t, reach_iff]
    have ht : t.Nonempty := ⟨v, (mem v).mpr ⟨h, .root⟩⟩
    obtain ⟨y, hy, low⟩ := Finset.exists_min_image t (number a) ht
    obtain ⟨residual, p⟩ := (mem y).mp hy
    obtain ⟨x, hx, e⟩ := s.stuck y residual
    have q : Path a x y := .step .root e
    have r := q.append p
    have eq := le_antisymm (number_mono q) (low x ((mem x).mpr ⟨hx, r⟩))
    exact ⟨x, y, e, (number_iff.mp eq).2, r⟩
  · rintro ⟨x, y, e, p, q⟩
    rcases List.mem_append.mp (s.perm.mem_iff.mpr (List.mem_finRange v)) with hv | hv
    · obtain ⟨hy, le⟩ := s.earlier p (s.earlier q hv).1
      exact (le.not_gt (s.before y hy x (List.mem_finRange _) e).2).elim
    · exact hv

/-- The order of source choices affects neither the emitted set nor the remainder. -/
theorem unique {xs ys : List (Fin n)}
    (s : Spec a (List.finRange n) out rest) (t : Spec a (List.finRange n) xs ys) :
    out.Perm xs ∧ rest.Perm ys := by
  have left := List.nodup_append.mp (s.perm.symm.nodup (List.nodup_finRange _))
  have right := List.nodup_append.mp (t.perm.symm.nodup (List.nodup_finRange _))
  have same (v) := (s.blocked v).trans (t.blocked v).symm
  refine ⟨(List.perm_ext_iff_of_nodup left.1 right.1).mpr ?_,
    (List.perm_ext_iff_of_nodup left.2.1 right.2.1).mpr same⟩
  intro v
  constructor
  · intro hv
    exact (List.mem_append.mp (t.perm.mem_iff.mpr (List.mem_finRange v))).resolve_right
      fun hy => left.2.2 v hv v ((same v).mpr hy) rfl
  · intro hv
    exact (List.mem_append.mp (s.perm.mem_iff.mpr (List.mem_finRange v))).resolve_right
      fun hr => right.2.2 v hv v ((same v).mp hr) rfl

/-- An empty residual list certifies acyclicity. -/
theorem empty_iff (s : Spec a (List.finRange n) out rest) : rest = [] ↔ ¬ cycle a := by
  constructor
  · intro h c
    obtain ⟨x, y, e, p⟩ := (cycle_iff a).mp c
    have m := (s.blocked x).mpr ⟨_, _, e, p, .root⟩
    simp [h] at m
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨u, v, e, p, _⟩ := (s.blocked x).mp hx
    exact h ((cycle_iff a).mpr ⟨u, v, e, p⟩)

/-- The emitted list is a topological ordering exactly on acyclic inputs. -/
theorem topo_iff (s : Spec a (List.finRange n) out rest) : Topo a out ↔ ¬ cycle a := by
  refine ⟨Topo.acyclic, fun h => ?_⟩
  have perm : out.Perm (List.finRange n) := by
    simpa [(s.empty_iff).mpr h] using s.perm
  exact ⟨perm, fun x y e => (s.before y (perm.mem_iff.mpr (List.mem_finRange y))
    x (List.mem_finRange x) e).2⟩

end Kahn.Spec

theorem kahn_path (p : Path a x y) (h : y ∈ (kahn a).1) :
    x ∈ (kahn a).1 ∧ (kahn a).1.idxOf x ≤ (kahn a).1.idxOf y :=
  (kahn_spec a).earlier p h

/-- The residual vertices are precisely the vertices reachable from a cycle. -/
theorem kahn_blocked (a : Row n) (v : Fin n) :
    v ∈ (kahn a).2 ↔ ∃ x y, y ∈ a x ∧ Path a y x ∧ Path a x v :=
  (kahn_spec a).blocked v

theorem kahn_empty_iff (a : Row n) : (kahn a).2 = [] ↔ ¬ cycle a :=
  (kahn_spec a).empty_iff

theorem kahn_iff (a : Row n) : Topo a (kahn a).1 ↔ ¬ cycle a :=
  (kahn_spec a).topo_iff

end AlgorithmAnalysis.Search
