module
public import AlgorithmAnalysis.Graphs.Traversal.Bucket
public import AlgorithmAnalysis.Graphs.Tours.Check
public import AlgorithmAnalysis.Core.Cost

/-!
# Directed Euler trails by recursive cycle splicing

Each call looks for an outgoing arc in a list of unused arc IDs. The cost
counts these requests. The work of scanning, erasing and joining lists
depends on the representation and lies outside this count.
-/

@[expose] public section
namespace AlgorithmAnalysis.Tours
open Search
variable {n m : ℕ} (g : EdgeArray n m)

inductive Event | row

def walk : ℕ → Fin n → List (Fin m) → Measured Event (List (Fin m) × List (Fin m))
  | 0, _, es => .pure ([],es)
  | k+1, x, es =>
    (Measured.mk (es.find? (fun e => g.x e == x)) 1).bind fun edge =>
      match edge with
      | none => .pure ([],es)
      | some e => (walk k (g.y e) (es.erase e)).bind fun u =>
          (walk k x u.2).map fun v => (v.1 ++ e::u.1,v.2)

def run (s : Fin n) := walk g (m+1) s (List.finRange m)

def solve (s : Fin n) :=
  (run g s).map fun p =>
    if p.2.isEmpty && chain g s p.1 then some p.1 else none

def Balanced (es : List (Fin m)) (s t : Fin n) :=
  ∀ x, (es.map g.x).count x + (if x = t then 1 else 0) =
    (es.map g.y).count x + (if x = s then 1 else 0)

section Walk

variable {g} {es us vs rest : List (Fin m)} {e : Fin m} {x y z s t : Fin n} {k : ℕ}

/-- A sequence of composable arc IDs with specified endpoints. Distinct
use of IDs follows separately from the permutation invariant. -/
inductive Trace (g : EdgeArray n m) : Fin n → List (Fin m) → Fin n → Prop
  | nil {s : Fin n} : Trace g s [] s
  | cons {s t : Fin n} {e : Fin m} {es : List (Fin m)} : g.x e = s → Trace g (g.y e) es t → Trace g s (e :: es) t

theorem Trace.append (u : Trace g x us y) (v : Trace g y vs z) :
    Trace g x (us ++ vs) z := by
  induction u with
  | nil => exact v
  | cons first _ ih => exact .cons first (ih v)

theorem chain_iff : chain g s es ↔ ∃ t, Trace g s es t := by
  constructor
  · intro h
    induction es generalizing s with
    | nil => exact ⟨_, .nil⟩
    | cons e es ih =>
      rw [chain, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨t, q⟩ := ih h.2
      exact ⟨t, .cons h.1 q⟩
  · rintro ⟨_, q⟩
    induction q with
    | nil => rfl
    | cons first _ ih => simp [chain, first, ih]

theorem Balanced.perm (h : Balanced g us s t) (p : us.Perm es) :
    Balanced g es s t := by
  intro x
  rw [← (p.map g.x).count_eq, ← (p.map g.y).count_eq]
  exact h x

theorem balance_cons (first : g.x e = s) :
    Balanced g (e :: es) s t ↔ Balanced g es (g.y e) t := by
  unfold Balanced
  apply forall_congr'
  intro v
  simp only [List.map_cons, List.count_cons, beq_iff_eq, first, eq_comm (a := v)]
  omega

theorem Trace.balance (q : Trace g s es t) : Balanced g es s t := by
  induction q with
  | nil => simp [Balanced]
  | cons first _ ih => exact (balance_cons first).mpr ih

theorem Balanced.erase (b : Balanced g es s t) (mem : e ∈ es) (first : g.x e = s) :
    Balanced g (es.erase e) (g.y e) t :=
  (balance_cons first).mp (b.perm (List.perm_cons_erase mem))

theorem Balanced.residual (b : Balanced g es x t) (p : (us ++ rest).Perm es)
    (q : Trace g x us t) (s : Fin n) : Balanced g rest s s := by
  intro v
  have all := b.perm p.symm v
  simp only [List.map_append, List.count_append] at all
  have used := q.balance v
  omega

/-- The unused arc list contains no arc out of this vertex. -/
def Exhausted (g : EdgeArray n m) (es : List (Fin m)) (s : Fin n) :=
  ∀ e ∈ es, g.x e ≠ s

theorem Balanced.stop (b : Balanced g es s t) (dead : Exhausted g es s) : s = t := by
  have zero : (es.map g.x).count s = 0 := List.count_eq_zero.mpr (by
    intro mem
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    exact dead e he eq)
  by_contra ne
  have h := b s
  rw [zero, ite_eq_right ne, ite_eq_left rfl] at h
  omega

theorem splice_perm {us' : List (Fin m)} (mem : e ∈ es)
    (u : (us ++ us').Perm (es.erase e)) (v : (vs ++ rest).Perm us') :
    ((vs ++ e :: us) ++ rest).Perm es := by
  have swap : ((vs ++ e :: us) ++ rest).Perm ((e :: us ++ vs) ++ rest) :=
    List.perm_append_comm.append_right rest
  apply swap.trans
  rw [List.append_assoc, List.cons_append]
  exact (((v.append_left us).trans u).cons e).trans (List.perm_cons_erase mem).symm

theorem walk_work (g : EdgeArray n m) (s : Fin n) (bound : es.length < k) :
    let u := walk g k s es
    (u.value.1 ++ u.value.2).Perm es ∧ u.cost = 2 * u.value.1.length + 1 := by
  induction k generalizing es s with
  | zero => omega
  | succ k ih =>
    rw [walk]
    cases found : es.find? (fun e => g.x e == s) with
    | none => exact ⟨List.Perm.refl _, rfl⟩
    | some e =>
      have mem := List.mem_of_find?_eq_some found
      have b : (es.erase e).length < k := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      obtain ⟨u, costU⟩ := ih (g.y e) b
      have len := u.length_eq
      rw [List.length_append] at len
      obtain ⟨v, costV⟩ := ih s
        (show (walk g k (g.y e) (es.erase e)).value.2.length < k by omega)
      refine ⟨splice_perm mem u v, ?_⟩
      simp only [Measured.bind, Measured.map, List.length_append, List.length_cons]
      omega

/-- After splicing, the unused list has no outgoing arc at any visited vertex. -/
structure Splice (g : EdgeArray n m) (s t : Fin n) (used rest : List (Fin m)) : Prop where
  path : Trace g s used t
  closed : Exhausted g rest s
  head : ∀ e ∈ used, Exhausted g rest (g.y e)

theorem walk_balanced (b : Balanced g es s t) (bound : es.length < k) :
    let u := walk g k s es
    Splice g s t u.value.1 u.value.2 := by
  induction k generalizing es s t with
  | zero => omega
  | succ k ih =>
    rw [walk]
    cases found : es.find? (fun e => g.x e == s) with
    | none =>
      have dead : Exhausted g es s := fun e he h =>
        List.find?_eq_none.mp found e he (beq_iff_eq.mpr h)
      obtain rfl := b.stop dead
      exact ⟨.nil, dead, by simp [Measured.bind, Measured.pure]⟩
    | some e =>
      have mem := List.mem_of_find?_eq_some found
      have first := List.find?_some found
      rw [beq_iff_eq] at first
      have boundU : (es.erase e).length < k := by
        rw [List.length_erase_of_mem mem]
        have := List.length_pos_of_mem mem
        omega
      let U := walk g k (g.y e) (es.erase e)
      have bu := b.erase mem first
      have u := ih bu boundU
      have pu := (walk_work g (g.y e) boundU).1
      have bv := bu.residual pu u.path s
      have boundV : U.value.2.length < k := by
        have len := pu.length_eq
        rw [List.length_append] at len
        unfold U
        omega
      let V := walk g k s U.value.2
      have v := ih bv boundV
      have pv := (walk_work g s boundV).1
      have lift {a : Fin n} (dead : Exhausted g U.value.2 a) :
          Exhausted g V.value.2 a :=
        fun f mf => dead f (pv.mem_iff.mp (List.mem_append_right _ mf))
      change Splice g s t (V.value.1 ++ e :: U.value.1) V.value.2
      refine ⟨v.path.append (.cons first u.path), v.closed, ?_⟩
      intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact v.head j h
      · rcases List.mem_cons.mp h with rfl | h
        · exact lift u.closed
        · exact lift (u.head j h)

/-- Outgoing neighbors, with one entry per arc ID. -/
def arcs (g : EdgeArray n m) : Bucket.Row n := fun x =>
  ((List.finRange m).filter (fun e => g.x e == x)).map g.y

theorem mem_arcs : y ∈ arcs g x ↔ ∃ e, g.x e = x ∧ g.y e = y := by
  simp [arcs]

theorem Trace.reach (q : Trace g x es y) (start : Path (arcs g) s x) :
    ∀ e ∈ es, Path (arcs g) s (g.x e) := by
  induction q with
  | nil => simp
  | @cons a b e l first _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · rw [first]
      exact start
    · exact ih (start.step (mem_arcs.mpr ⟨e, first, rfl⟩)) j h

theorem Splice.exhausted (u : Splice g s t us rest)
    (p : (us ++ rest).Perm (List.finRange m)) (h : Path (arcs g) s x) :
    Exhausted g rest x := by
  induction h with
  | root => exact u.closed
  | step _ edge ih =>
    obtain ⟨e, rfl, rfl⟩ := mem_arcs.mp edge
    rcases List.mem_append.mp (p.mem_iff.mpr (List.mem_finRange e)) with he | he
    · exact u.head e he
    · exact False.elim (ih e he rfl)

end Walk

theorem work (s : Fin n) :
    let u := run g s
    (u.value.1 ++ u.value.2).Perm (List.finRange m) ∧ u.cost = 2*u.value.1.length+1 := by
  unfold run
  apply walk_work
  simp

/-- Each arc in a balanced input belongs to the trail precisely when
its tail is reachable. The unused arcs form a balanced remainder. -/
theorem partition (s t : Fin n) (b : Balanced g (List.finRange m) s t) :
    let u := run g s
    Trace g s u.value.1 t ∧ Balanced g u.value.2 s s ∧
    (∀ e, e ∈ u.value.1 ↔ Path (arcs g) s (g.x e)) ∧
    (∀ e, e ∈ u.value.2 ↔ ¬Path (arcs g) s (g.x e)) := by
  have q := walk_balanced b (k := m + 1) (by simp)
  have p := (work g s).1
  have located (e : Fin m) := List.mem_append.mp (p.mem_iff.mpr (List.mem_finRange e))
  have used : ∀ e ∈ (run g s).value.1, Path (arcs g) s (g.x e) := q.path.reach .root
  have rest (e : Fin m) (he : e ∈ (run g s).value.2) (h : Path (arcs g) s (g.x e)) :
      False := q.exhausted p h e he rfl
  refine ⟨q.path, b.residual p q.path s, fun e => ⟨used e, ?_⟩, fun e => ⟨rest e, ?_⟩⟩
  · exact fun h => (located e).resolve_right fun he => rest e he h
  · exact fun h => (located e).resolve_left fun he => h (used e he)

theorem run_complete (s t : Fin n) (b : Balanced g (List.finRange m) s t)
    (reach : ∀ e, Path (arcs g) s (g.x e)) :
    (run g s).value.2 = [] ∧ Euler g s (run g s).value.1 ∧ Trace g s (run g s).value.1 t := by
  obtain ⟨q, _, _, rest⟩ := partition g s t b
  have empty : (run g s).value.2 = [] := List.eq_nil_iff_forall_not_mem.mpr
    fun e he => (rest e).mp he (reach e)
  have p := (work g s).1
  rw [empty, List.append_nil] at p
  exact ⟨empty, ⟨p, chain_iff.mpr ⟨t, q⟩⟩, q⟩

/-- Prescribed endpoints allow open trails as well as circuits. Vertices
outside the support of the input need no connectivity hypothesis. -/
theorem trail_iff (s t : Fin n) :
    (∃ l, l.Perm (List.finRange m) ∧ Trace g s l t) ↔
      Balanced g (List.finRange m) s t ∧ ∀ e, Path (arcs g) s (g.x e) := by
  constructor
  · rintro ⟨l, p, q⟩
    exact ⟨q.balance.perm p, fun e => q.reach .root e (p.mem_iff.mpr (List.mem_finRange e))⟩
  · rintro ⟨b, reach⟩
    obtain ⟨_, u, q⟩ := run_complete g s t b reach
    exact ⟨_, u.1, q⟩

theorem euler_iff (s : Fin n) :
    (∃ l, Euler g s l) ↔
      (∃ t, Balanced g (List.finRange m) s t) ∧ ∀ e, Path (arcs g) s (g.x e) := by
  constructor
  · rintro ⟨l, p, h⟩
    obtain ⟨t, q⟩ := chain_iff.mp h
    obtain ⟨b, reach⟩ := (trail_iff g s t).mp ⟨_, p, q⟩
    exact ⟨⟨_, b⟩, reach⟩
  · rintro ⟨⟨t, b⟩, reach⟩
    exact ⟨_, (run_complete g s t b reach).2.1⟩

theorem feasible (s : Fin n) (ok : ∃ l, Euler g s l) :
    (run g s).value.2 = [] ∧ Euler g s (run g s).value.1 := by
  obtain ⟨⟨t, b⟩, reach⟩ := (euler_iff g s).mp ok
  obtain ⟨empty, answer, _⟩ := run_complete g s t b reach
  exact ⟨empty, answer⟩

theorem solve_spec (s : Fin n) :
    let z := solve g s
    z.cost ≤ 2*m+1 ∧ (∀ l, z.value = some l → Euler g s l ∧ z.cost = 2*m+1) ∧
    (z.value = none ↔ ¬∃ l, Euler g s l) := by
  obtain ⟨p, cost⟩ := work g s
  have len := p.length_eq
  rw [List.length_append, List.length_finRange] at len
  have costZ : (solve g s).cost = 2 * (run g s).value.1.length + 1 := cost
  have success (l : List (Fin m)) (h : (solve g s).value = some l) :
      Euler g s l ∧ (solve g s).cost = 2 * m + 1 := by
    simp only [solve, Measured.map] at h
    split at h
    · next good =>
      rw [Bool.and_eq_true, List.isEmpty_iff] at good
      rw [good.1, List.append_nil] at p
      rw [good.1, List.length_nil] at len
      rw [← Option.some.inj h]
      exact ⟨⟨p, good.2⟩, by omega⟩
    · contradiction
  refine ⟨show (solve g s).cost ≤ 2 * m + 1 by omega, success, ?_⟩
  constructor
  · intro h ok
    obtain ⟨empty, answer⟩ := feasible g s ok
    simp [solve, Measured.map, empty, answer.2] at h
  · intro impossible
    cases h : (solve g s).value with
    | none => rfl
    | some l => exact False.elim (impossible ⟨l, (success l h).1⟩)

end AlgorithmAnalysis.Tours
