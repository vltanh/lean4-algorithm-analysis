module
public import AlgorithmAnalysis.Graphs.Paths.Certificates

/-!
# Signed single-source distances by relaxation

Every finite label has a walk witness throughout a scan. A full scan can advance
a bound by at least one arc, even when the scan order is adversarial. After
`n - 1` scans, a strictly improving walk must use a negative closed subwalk.
A final scan and a search from the improved vertices identify precisely the
destinations reachable through such a subwalk.
-/

@[expose] public section

namespace AlgorithmAnalysis.Closure
open Cost
variable {n : ℕ} {g : Input n} {s x y : Fin n} {w : ℤ}

/-- A negative closed walk can be repeated on a route from `s` to `y`. -/
def Affected (g : Input n) (s y : Fin n) : Prop :=
  ∃ p a b c, Walk g s p a ∧ Walk g p p c ∧ c < 0 ∧ Walk g p y b

theorem Affected.append (h : Affected g s x) (v : Walk g x y w) : Affected g s y := by
  obtain ⟨p, a, b, c, u, loop, lt, t⟩ := h
  exact ⟨p, a, b + w, c, u, loop, lt, t.join v⟩

theorem Affected.unbounded (h : Affected g s y) (z : ℤ) : ∃ w ≤ z, Walk g s y w := by
  obtain ⟨p, a, b, c, u, loop, lt, t⟩ := h
  obtain ⟨l, hl, r⟩ := repeat_loop u t loop (by omega) (a + b - z).toNat
  exact ⟨l, by omega, r⟩

namespace Scan

abbrev Row (n : ℕ) := Vector Cost n

def Witnessed (g : Input n) (s : Fin n) (d : Row n) : Prop :=
  ∀ i : Fin n, d[i] = inf ∨ ∃ a, d[i] = val a ∧ Walk g s i a

def Preserves (d r : Row n) : Prop := ∀ (i : Fin n) z, le d[i] z → le r[i] z

def initial (s : Fin n) := Vector.ofFn (seed s)

theorem first (g : Input n) (s : Fin n) : Witnessed g s (initial s) := by
  intro i
  by_cases h : i = s
  · subst i
    exact .inr ⟨0, by simp [initial, seed], .nil s⟩
  · exact .inl (by simp [initial, seed, h])

def update (g : Input n) (x : Fin n) (d : Row n) (y : Fin n) :=
  d.set y (better d[y] (add d[x] (val ((g x y).getD 0))))

theorem relax_eq (g : Input n) (d : Row n) (x : Fin n) :
    relax g (arcs g) d x = (arcs g x).foldl (update g x) d := by
  simp [relax]
  rfl

theorem edge_iff : y ∈ arcs g x ↔ ∃ w, g x y = some w := by
  simp [arcs, Option.isSome_iff_exists]

variable {d r : Row n}

theorem saved (g : Input n) (x y : Fin n) (d : Row n) : Preserves d (update g x d y) := by
  intro i z hz
  by_cases h : y = i
  · subst i
    simpa [update] using (show le d[y] z ∨ le (add d[x] (val ((g x y).getD 0))) z from .inl hz)
  · simpa [update, Vector.getElem_set, Fin.ext_iff.mpr.mt h] using hz

theorem offered (e : g x y = some w) (z : ℤ) (h : le d[x] z) :
    le (update g x d y)[y] (z + w) := by
  simp [update, e]
  exact .inr ((add_iff ..).mpr ⟨z, w, h, le_rfl, le_rfl⟩)

theorem Witnessed.after_update (H : Witnessed g s d) (e : g x y = some w) :
    Witnessed g s (update g x d y) := by
  intro i
  by_cases h : y = i
  · subst i
    have eq : (update g x d y)[y] = better d[y] (add d[x] (val w)) := by simp [update, e]
    rw [eq]
    rcases H x with hx | ⟨a, hx, u⟩
    · have h : ∀ c, better c inf = c := by intro c; cases c <;> rfl
      rw [hx, show add inf (val w) = inf by rfl, h]
      exact H y
    rcases H y with hy | ⟨b, hy, v⟩
    · exact .inr ⟨a+w, by rw [hx, hy]; simp [better, add], u.join (.arc e)⟩
    · rcases le_total b (a+w) with l|l
      · exact .inr ⟨b, by rw [hx, hy]; simp [better, add, min_eq_left l], v⟩
      · exact .inr ⟨a+w, by rw [hx, hy]; simp [better, add, min_eq_right l], u.join (.arc e)⟩
  · simpa [update, Vector.getElem_set, Fin.ext_iff.mpr.mt h] using H i

/-- On a row, in-place updates may lower the label of the row vertex itself. -/
theorem outgoing (g : Input n) (x : Fin n) (d : Row n) (l : List (Fin n))
    (valid : ∀ i ∈ l, i ∈ arcs g x) :
    let r := l.foldl (update g x) d
    Preserves d r ∧ (Witnessed g s d → Witnessed g s r) ∧
    ∀ y ∈ l, ∀ w, g x y = some w → ∀ z, le d[x] z → le r[y] (z+w) := by
  induction l generalizing d with
  | nil => exact ⟨fun _ _ h => h, id, by simp⟩
  | cons i l ih =>
    obtain ⟨w, e⟩ := edge_iff.mp (valid i (by simp))
    have keep := saved g x i d
    obtain ⟨stay, sound, offer⟩ :=
      ih (update g x d i) (fun j h => valid j (List.mem_cons_of_mem i h))
    refine ⟨fun j z h => stay j z (keep j z h), fun h => sound (h.after_update e), ?_⟩
    intro y hy a ha z hz
    rcases List.mem_cons.mp hy with rfl | h
    · exact stay _ _ (offered ha _ hz)
    · exact offer y h a ha z (keep _ _ hz)

def scan (g : Input n) (d : Row n) (l : List (Fin n)) := l.foldl (relax g (arcs g)) d

theorem scan_spec (g : Input n) (d : Row n) (l : List (Fin n)) :
    let r := scan g d l
    Preserves d r ∧ (Witnessed g s d → Witnessed g s r) ∧
    ∀ x ∈ l, ∀ y w, g x y = some w → ∀ z, le d[x] z → le r[y] (z+w) := by
  induction l generalizing d with
  | nil => exact ⟨fun _ _ h => h, id, by simp⟩
  | cons i l ih =>
    have row := outgoing (s := s) g i d (arcs g i) (fun _ h => h)
    rw [← relax_eq] at row
    obtain ⟨keep, witness, sent⟩ := row
    obtain ⟨stay, sound, offer⟩ := ih (relax g (arcs g) d i)
    refine ⟨fun j z h => stay j z (keep j z h), fun h => sound (witness h), ?_⟩
    intro x hx y w e z hz
    rcases List.mem_cons.mp hx with rfl | h
    · exact stay _ _ (sent y (edge_iff.mpr ⟨w, e⟩) w e z hz)
    · exact offer x h y w e z (keep _ _ hz)

def stage (g : Input n) (s : Fin n) : ℕ → Row n
  | 0 => initial s
  | k+1 => scan g (stage g s k) (List.finRange n)

theorem rounds_eq (g : Input n) (s : Fin n) : rounds g (seed s) = stage g s (n-1) := by
  have fold (l : List ℕ) :
      l.foldl (fun d _ => scan g d (List.finRange n)) (initial s) = stage g s l.length := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton _ _ ih => simp [List.foldl_append, ih, stage]
  simpa [rounds, Std.Legacy.Range.size, scan, initial] using fold (List.range' 0 (n-1))

theorem stage_sound (g : Input n) (s : Fin n) (k : ℕ) : Witnessed g s (stage g s k) := by
  induction k with
  | zero => exact first g s
  | succ k ih => exact (scan_spec g _ _).2.1 ih

theorem retain {i j : ℕ} (h : i ≤ j) : Preserves (stage g s i) (stage g s j) := by
  induction h with
  | refl => exact fun _ _ hz => hz
  | step _ ih =>
    intro v z hz
    exact (scan_spec (s := s) g _ _).1 v z (ih v z hz)

theorem advance {k : ℕ} (e : g x y = some w) {z : ℤ} (h : le (stage g s k)[x] z) :
    le (stage g s (k+1))[y] (z+w) :=
  (scan_spec (s := s) g _ _).2.2 x (List.mem_finRange x) y w e z h

/-- Induction by appending one arc at a time. -/
theorem along {P : Fin n → ℤ → Prop} (root : P s 0)
    (next : ∀ x y a b, Walk g s x a → P x a → g x y = some b → P y (a+b))
    (h : Walk g s y w) : P y w := by
  suffices ∀ x y b, Walk g x y b → ∀ a, Walk g s x a → P x a → P y (a+b) by
    simpa using this s y w h 0 (.nil s) root
  intro x y b t
  induction t with
  | nil => simp
  | arc e => exact fun _ u hit => next _ _ _ _ u hit e
  | join u _ ih it =>
    intro a v hit
    rw [← add_assoc]
    exact it _ (v.join u) (ih _ v hit)

/-- Every vertex in the set has a recorded prefix and a remaining walk
to the endpoint. Thus a repeated vertex either closes a negative walk or
needs no further pass to account for the detour. -/
def Covered (g : Input n) (s x : Fin n) (a : ℤ) : Prop :=
  ∃ V : Finset (Fin n), x ∈ V ∧ le (stage g s (V.card-1))[x] a ∧
  ∀ p ∈ V, ∃ i j, Walk g s p i ∧ Walk g p x j ∧ i + j ≤ a ∧
    le (stage g s (V.card-1))[p] i

theorem cover_or_cycle (h : Walk g s y w) : Covered g s y w ∨ Affected g s y := by
  apply along (P := fun x a => Covered g s x a ∨ Affected g s x) _ _ h
  · have zero : le (stage g s 0)[s] 0 := by simp [stage, initial, seed, le]
    refine .inl ⟨{s}, by simp, by simpa using zero, ?_⟩
    intro p hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨0, 0, .nil _, .nil _, by simp, by simpa using zero⟩
  intro x y a b u prev e
  rcases prev with ⟨V, hx, hit, split⟩ | bad
  · by_cases hy : y ∈ V
    · obtain ⟨i, j, pre, post, sub, bound⟩ := split y hy
      by_cases neg : j+b < 0
      · exact .inr ⟨y, i, 0, j+b, pre, post.join (.arc e), neg, .nil _⟩
      refine .inl ⟨V, hy, mono bound (by omega), ?_⟩
      intro p hp
      obtain ⟨c, d, v, t, l, r⟩ := split p hp
      exact ⟨c, d+b, v, t.join (.arc e), by omega, r⟩
    · have pos : 0 < V.card := Finset.card_pos.mpr ⟨_, hx⟩
      have eq : (insert y V).card - 1 = V.card - 1 + 1 := by
        rw [Finset.card_insert_of_notMem hy]; omega
      have reached := advance e hit
      refine .inl ⟨insert y V, by simp, by rw [eq]; exact reached, ?_⟩
      rw [eq]
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨a+b, 0, u.join (.arc e), .nil _, by simp, reached⟩
      obtain ⟨c, d, v, t, l, r⟩ := split p hp
      exact ⟨c, d+b, v, t.join (.arc e), by omega, retain (Nat.le_succ _) p c r⟩
  · exact .inr (bad.append (.arc e))

theorem bound_or_cycle (h : Walk g s y w) :
    le (stage g s (n-1))[y] w ∨ Affected g s y := by
  rcases cover_or_cycle h with ⟨V, _, hit, _⟩ | bad
  · have size : V.card ≤ n := by simpa using Finset.card_le_univ V
    exact .inl (retain (Nat.sub_le_sub_right size 1) y w hit)
  · exact .inr bad

def changed (g : Input n) (s : Fin n) :=
  (List.finRange n).filter fun i => (stage g s (n-1+1))[i] != (stage g s (n-1))[i]

theorem changed_iff : y ∈ changed g s ↔
    (stage g s (n-1+1))[y] ≠ (stage g s (n-1))[y] := by simp [changed]

theorem change_cycle (h : y ∈ changed g s) : Affected g s y := by
  have changed := changed_iff.mp h
  have keep := retain (g := g) (s := s) (Nat.le_succ (n-1))
  rcases stage_sound g s (n-1+1) y with hn | ⟨w, hn, u⟩
  · rcases stage_sound g s (n-1) y with ho | ⟨a, ho, _⟩
    · exact (changed (hn.trans ho.symm)).elim
    have b := keep y a (by rw [ho]; exact le_rfl)
    rw [hn] at b
    contradiction
  rcases bound_or_cycle u with bound | bad
  · exfalso
    apply changed
    rcases stage_sound g s (n-1) y with ho | ⟨a, ho, _⟩
    · rw [ho] at bound; contradiction
    have b := keep y a (by rw [ho]; exact le_rfl)
    rw [hn] at b
    rw [ho] at bound
    exact hn.trans ((congrArg val (le_antisymm b bound)).trans ho.symm)
  · exact bad

def marked (g : Input n) (s y : Fin n) : Bool :=
  (Bucket.dfs (arcs g) (changed g s)).1[y].isSome

def net (g : Input n) : Bucket.Net n := ⟨arcs g, fun _ => []⟩

theorem marked_iff : marked g s y ↔ ∃ i, Bucket.Walk (net g) (changed g s) y i := by
  have spec := Bucket.verified (net g) (changed g s)
  rw [marked, Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, spec.1 y i h⟩
  · rintro ⟨i, h⟩
    obtain ⟨j, _, e⟩ := spec.2 y i h
    exact ⟨j, e⟩

theorem marked_affected (h : marked g s y) : Affected g s y := by
  obtain ⟨i, path⟩ := marked_iff.mp h
  clear h
  induction path with
  | root e => exact change_cycle e
  | zero _ e ih =>
    obtain ⟨_, a⟩ := edge_iff.mp e
    exact ih.append (.arc a)
  | one _ e => simp [net] at e

theorem bound_or_marked (h : Walk g s y w) : le (stage g s (n-1))[y] w ∨ marked g s y := by
  apply along (P := fun x a => le (stage g s (n-1))[x] a ∨ marked g s x) _ _ h
  · exact .inl (retain (Nat.zero_le _) s 0 (by simp [stage, initial, seed, le]))
  intro x y a b _ prev e
  rcases prev with hit | seen
  · by_cases hy : y ∈ changed g s
    · exact .inr (marked_iff.mpr ⟨0, .root hy⟩)
    have eq := not_not.mp (changed_iff.not.mp hy)
    exact .inl (eq ▸ advance e hit)
  · obtain ⟨i, u⟩ := marked_iff.mp seen
    exact .inr (marked_iff.mpr ⟨i, u.zero (edge_iff.mpr ⟨b, e⟩)⟩)

theorem read_result (g : Input n) (s y : Fin n) :
    bellmanFord g s y = if marked g s y then neg else (stage g s (n-1))[y] := by
  simp only [bellmanFord, cache_at, rounds_eq]
  rfl

end Scan

open Scan

/-- The in-place Bellman–Ford algorithm computes the exact signed row.
The propagation search covers precisely those destinations for which
the walk cost is unbounded below. -/
theorem bellmanFord_exact (g : Input n) (s : Fin n) : Exact g (bellmanFord g s) s := by
  intro y z
  rw [read_result]
  split
  next seen => exact ⟨fun _ => (marked_affected seen).unbounded z, fun _ => trivial⟩
  next unseen =>
    constructor
    · intro bound
      rcases stage_sound g s (n-1) y with h | ⟨w, h, u⟩
      · rw [h] at bound; contradiction
      rw [h] at bound
      exact ⟨w, bound, u⟩
    · rintro ⟨w, l, u⟩
      exact mono ((bound_or_marked u).resolve_right unseen) l

/-- The marker records a negative closed walk on a route to the destination. -/
theorem bellmanFord_neg_iff (g : Input n) (s y : Fin n) :
    bellmanFord g s y = neg ↔ Affected g s y := by
  constructor
  · rw [read_result]
    split
    next seen => exact fun _ => marked_affected seen
    next =>
      intro h
      rcases stage_sound g s (n-1) y with e | ⟨_, e, _⟩ <;> rw [e] at h <;> contradiction
  · intro bad
    have all (z : ℤ) := (bellmanFord_exact g s y z).mpr (bad.unbounded z)
    cases h : bellmanFord g s y with
    | neg => rfl
    | inf =>
      have e := all 0
      rw [h] at e; contradiction
    | val a =>
      have e := all (a-1)
      rw [h] at e
      exact (show ¬a ≤ a-1 by omega).elim e

/-- An extra pass changes a label exactly when some negative closed
walk is reachable from the source. -/
theorem bellmanFord_cycle_iff (g : Input n) (s : Fin n) :
    changed g s ≠ [] ↔ ∃ p a c, Walk g s p a ∧ Walk g p p c ∧ c < 0 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨x, a, _, c, u, loop, lt, _⟩ := change_cycle hp
    exact ⟨x, a, c, u, loop, lt⟩
  · rintro ⟨p, a, c, u, loop, lt⟩ empty
    have h := (bellmanFord_neg_iff g s p).mpr ⟨p, a, 0, c, u, loop, lt, .nil _⟩
    rw [read_result] at h
    split at h
    next seen =>
      obtain ⟨i, t⟩ := marked_iff.mp seen
      rw [empty] at t
      clear seen u loop
      induction t with
      | root e => simp at e
      | zero _ _ ih | one _ _ ih => exact ih
    next =>
      rcases stage_sound g s (n-1) p with e | ⟨_, e, _⟩ <;> rw [e] at h <;> contradiction

/-- A certified single-source solver that uses only edge relaxations and DFS. -/
def signedRow (g : Input n) (s : Fin n) : {d // Exact g d s} :=
  ⟨bellmanFord g s, bellmanFord_exact g s⟩

/-- Integer threshold queries distinguish all tagged costs. -/
theorem Cost.eq_of_tests {a b : Cost} (h : ∀ z, le a z ↔ le b z) : a = b := by
  cases a <;> cases b <;> simp [le] at h ⊢
  · rename_i b
    exact (h b).false
  · rename_i a
    exact (h a).false
  · rename_i a b
    exact le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)
  · rename_i a
    have := h (a-1)
    omega
  · rename_i b
    have := h (b-1)
    omega

theorem Exact.unique {a b : Labels n} (ha : Exact g a s) (hb : Exact g b s) : a = b := by
  funext y
  exact Cost.eq_of_tests fun z => (ha y z).trans (hb y z).symm

/-- Single-source relaxation and signed matrix closure agree on every tag and cost. -/
theorem bellmanFord_eq_floyd (g : Input n) (s : Fin n) :
    bellmanFord g s = floyd g s :=
  (bellmanFord_exact g s).unique (verified g s)

theorem floyd_neg_iff (g : Input n) (s y : Fin n) :
    floyd g s y = neg ↔ Affected g s y := by
  rw [← bellmanFord_eq_floyd, bellmanFord_neg_iff]

end AlgorithmAnalysis.Closure
