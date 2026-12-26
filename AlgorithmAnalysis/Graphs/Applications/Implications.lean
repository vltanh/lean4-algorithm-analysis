module
public import AlgorithmAnalysis.Graphs.Traversal.Postorder
public import AlgorithmAnalysis.Graphs.Applications.Clauses

/-!
# Constructing models and two-colorings from depth-first forests

A component key is its first index in reverse finish order. The charge is
the number of stack pops in the passes. Preparing the two graphs, indexing
the order and testing keys are outside that charge.
-/

@[expose] public section
namespace AlgorithmAnalysis.Postorder
open Bucket Search

variable {n : ℕ}

def ranks (a : Row n) :=
  (forest a (List.finRange n)).bind fun z =>
    (forest (transpose a) z.order).map fun u =>
      cache fun i => z.order.idxOf ((u.tag i).getD i)

/-- The key at `x` is the least reverse finish index of any vertex
reachable from `x`. The vertex attaining it can reach `x` in turn. -/
theorem rank_min (a : Row n) (x : Fin n) :
    ∃ r, Path a x r ∧ Path a r x ∧ (ranks a).value x = (order a).idxOf r ∧
      ∀ y, Path a x y → (ranks a).value x ≤ (order a).idxOf y := by
  have perm := (forest_spec a (List.finRange n) .rfl).2.1
  obtain ⟨r, tag, p, low⟩ := (forest_spec (transpose a) (order a) perm).2.2 x
  have xr := transpose_path.mp p
  have least (y : Fin n) (h : Path a x y) := low y (transpose_path.mpr h)
  have key : (ranks a).value x = (order a).idxOf r := by
    change cache (fun i => (order a).idxOf
      (((forest (transpose a) (order a)).value.tag i).getD i)) x = _
    rw [cache_at, tag]
    rfl
  exact ⟨r, xr, first_reachable xr least, key, fun y h => key.trans_le (least y h)⟩

theorem rank_lt (a : Row n) (x : Fin n) : (ranks a).value x < n := by
  obtain ⟨r, _, _, key, _⟩ := rank_min a x
  have perm : (order a).Perm (List.finRange n) := (forest_spec _ _ .rfl).2.1
  have lt := List.idxOf_lt_length_of_mem (perm.mem_iff.mpr (List.mem_finRange r))
  rw [key]
  simpa [perm.length_eq] using lt

theorem ranks_spec (a : Row n) :
    let z := ranks a
    z.cost = work a + work (transpose a) ∧
      (∀ x y, Path a x y → z.value x ≤ z.value y) ∧
      ∀ x y, z.value x = z.value y ↔ Path a x y ∧ Path a y x := by
  have mono (x y : Fin n) (p : Path a x y) : (ranks a).value x ≤ (ranks a).value y := by
    obtain ⟨r, yr, _, key, _⟩ := rank_min a y
    obtain ⟨_, _, _, _, least⟩ := rank_min a x
    exact (least r (p.append yr)).trans_eq key.symm
  refine ⟨(kosaraju_spec a).1, mono, ?_⟩
  intro x y
  constructor
  · intro eq
    obtain ⟨r, xr, rx, keyX, _⟩ := rank_min a x
    obtain ⟨s, ys, sy, keyY, _⟩ := rank_min a y
    have perm : (order a).Perm (List.finRange n) := (forest_spec _ _ .rfl).2.1
    have e := (List.idxOf_inj (perm.mem_iff.mpr (List.mem_finRange r))).mp
      (keyX.symm.trans (eq.trans keyY))
    subst s
    exact ⟨xr.append sy, ys.append rx⟩
  · rintro ⟨xy, yx⟩
    exact le_antisymm (mono x y xy) (mono y x yx)

def model (a : Row n) (inv : Fin n → Fin n) :=
  (ranks a).map fun k =>
    if ∀ i, k i ≠ k (inv i) then some (cache fun i => decide (k (inv i) < k i))
    else none

theorem model_spec (a : Row n) (inv : Fin n → Fin n) (dual : paired a inv) :
    let z := model a inv
    z.cost = work a + work (transpose a) ∧
    (∀ p, z.value = some p → Model a inv p) ∧
    (z.value = none ↔ ¬∃ p, Model a inv p) ∧
    (z.value = none ↔ ∃ i, Path a i (inv i) ∧ Path a (inv i) i) := by
  obtain ⟨cost, mono, same⟩ := ranks_spec a
  have failure : (model a inv).value = none ↔ ∃ i, Path a i (inv i) ∧ Path a (inv i) i := by
    simp [model, Measured.map, same]
  refine ⟨cost, ?_, ?_, failure⟩
  · intro p result
    simp only [model, Measured.map] at result
    split at result
    next ok =>
      obtain rfl := Option.some.inj result
      constructor
      · intro i
        have ne := ok i
        apply Bool.eq_iff_iff.mpr
        simp [dual.1]
        omega
      · intro i j e
        have forward := mono i j (.step .root e)
        have reverse := mono (inv j) (inv i) (.step .root (dual.2 i j e))
        simp only [cache_at, decide_eq_true_eq]
        omega
    next => contradiction
  · rw [failure, model_iff dual]
    simp [strong_iff]

def sat (f : Formula n) :=
  (model (implication f) opposite).map (Option.map fun v => cache fun i => v (lo i))

theorem sat_spec (f : Formula n) :
    let a := implication f
    let z := sat f
    z.cost = work a + work (transpose a) ∧
    (∀ p, z.value = some p → Holds f p) ∧
    (z.value = none ↔ ¬∃ p, Holds f p) := by
  obtain ⟨cost, correct, _, failure⟩ := model_spec _ _ (dual_edges f)
  refine ⟨cost, ?_, ?_⟩
  · intro p result
    obtain ⟨q, eq, rfl⟩ := Option.map_eq_some_iff.mp result
    simpa only [show cache (fun i => q (lo i)) = (fun i => q (lo i)) from funext (cache_at _)]
      using restrict_model (correct q eq)
  · simp [sat, Measured.map, failure, satisfiable_iff, strong_iff]

/-- An arc in either direction joins opposite sheets of the parity
lift. Both orientations of each such lifted edge are present. -/
theorem lift_edges {a : Row n} {x y : Fin n} (e : y ∈ a x ∨ x ∈ a y) :
    hi y ∈ liftParity a (lo x) ∧ lo x ∈ liftParity a (hi y) := by
  constructor
  · simp only [liftParity, cache_at, lo, dite_eq_left x.isLt]
    exact List.mem_map.mpr ⟨y, by simpa using e, rfl⟩
  · simp only [liftParity, cache_at, hi,
      dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n y.val))]
    exact List.mem_map.mpr ⟨x, by simpa using e.symm, rfl⟩

theorem lift_symmetric {a : Row n} {u v : Fin (n+n)} (e : v ∈ liftParity a u) :
    u ∈ liftParity a v := by
  obtain ⟨x, rfl | rfl⟩ := halves u
  · simp only [liftParity, cache_at, lo, dite_eq_left x.isLt] at e
    obtain ⟨y, adj, rfl⟩ := List.mem_map.mp e
    exact (lift_edges (a := a) (x := x) (y := y) (by simpa using adj)).2
  · simp only [liftParity, cache_at, hi,
      dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n x.val))] at e
    obtain ⟨y, adj, rfl⟩ := List.mem_map.mp e
    exact (lift_edges (a := a) (x := y) (y := x) (by simpa [or_comm] using adj)).1

theorem lift_rank_path (a : Row n) (u v : Fin (n+n)) :
    (ranks (liftParity a)).value u = (ranks (liftParity a)).value v ↔
    Path (liftParity a) u v := by
  rw [(ranks_spec _).2.2]
  refine ⟨And.left, fun p => ⟨p, ?_⟩⟩
  induction p with
  | root => exact .root
  | step _ e ih => exact (Path.step .root (lift_symmetric e)).append ih

theorem rank_doubled (a : Row n) (i : Fin n) :
    (ranks (liftParity a)).value (lo i) = (ranks (liftParity a)).value (hi i) ↔ doubled a i :=
  (lift_rank_path _ _ _).trans (reach_iff _ _ _).symm

def twoColor (a : Row n) :=
  (ranks (liftParity a)).map fun k =>
    if ∀ i : Fin n, k (lo i) ≠ k (hi i) then
      some (cache fun i => decide (k (lo i) < k (hi i)))
    else none

theorem twoColor_spec (a : Row n) :
    let b := liftParity a
    let z := twoColor a
    z.cost = work b + work (transpose b) ∧
    (∀ p, z.value = some p → Proper a p) ∧
    (z.value = none ↔ ¬∃ p, Proper a p) ∧
    (z.value = none ↔ ∃ i, doubled a i) := by
  have failure : (twoColor a).value = none ↔ ∃ i, doubled a i := by
    simp [twoColor, Measured.map, rank_doubled]
  refine ⟨(ranks_spec _).1, ?_, ?_, failure⟩
  · intro p result
    simp only [twoColor, Measured.map] at result
    split at result
    next ok =>
      obtain rfl := Option.some.inj result
      intro i j e
      have ne := ok i
      have l := (lift_rank_path a (lo i) (hi j)).mpr
        (.step .root (lift_edges (Or.inl e)).1)
      have r := (lift_rank_path a (lo j) (hi i)).mpr
        (.step .root (lift_edges (Or.inr e)).1)
      simp only [cache_at]
      intro eq
      have iff := Bool.eq_iff_iff.mp eq
      simp only [decide_eq_true_eq] at iff
      omega
    next => contradiction
  · rw [failure, proper_iff]
    simp

/-! ## Extending a model under literal assumptions -/

/-- Reachability from the assumptions. All arcs are in the first
bucket, so each unit of fuel used by the loop is a stack pop. -/
def consequences (a : Row n) (s : List (Fin n)) : Measured Event (Fin n → Bool) :=
  let z := dfs a s
  ⟨cache (fun i => (z.1[i]'i.isLt).isSome),
    2 * (s.length + arcs ⟨a, fun _ => []⟩) - z.2⟩

theorem consequences_spec (a : Row n) (s : List (Fin n)) :
    let z := consequences a s
    z.cost = s.length + (∑ i, if z.value i then (a i).length else 0) ∧
    ∀ i, z.value i ↔ ∃ x ∈ s, Path a x i := by
  let G : Net n := ⟨a, fun _ => []⟩
  let d := Vector.replicate n (none : Option ℕ)
  constructor
  · have budget : credits G d s [] ≤ 2 * (s.length + arcs G) := by
      have eq : arcs G = ∑ i, degree G i := by
        rw [arcs, ← List.sum_toFinset _ (List.nodup_finRange n)]
        congr 1
        ext
        simp
      simp [credits, rest, d, eq]
    obtain ⟨p, e, v, j, m, L, fuel⟩ := account budget 0
    obtain ⟨ep, ee, ev, ej, _⟩ := audit L
    simp [ones, G] at ev
    have time : (consequences a s).cost = p := by
      change 2 * (s.length + arcs G) - (loop G (2 * (s.length + arcs G)) 0 d s []).2 = p
      omega
    rw [time, ep, List.length_nil, Nat.add_zero]
    have split : e = ∑ i, if (consequences a s).value i then (a i).length else 0 := by
      have partition :
          (∑ i, if (consequences a s).value i then (a i).length else 0) +
            rest G (dfs a s).1 = rest G d := by
        unfold rest
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [consequences, cache_at, d, G, degree,
          List.length_nil, Nat.add_zero]
        cases (dfs a s).1[i] <;> simp
      exact Nat.add_right_cancel (ee.trans partition.symm)
    exact congrArg (s.length + ·) split
  · intro i
    simp only [consequences, cache_at, Option.isSome_iff_exists]
    have valid := verified G s
    constructor
    · rintro ⟨t, ht⟩
      have w := valid.1 i t ht
      clear ht
      induction w with
      | root h => exact ⟨_, h, .root⟩
      | zero _ edge ih =>
        obtain ⟨x, mem, p⟩ := ih
        exact ⟨_, mem, .step p edge⟩
      | one _ edge => simp [G] at edge
    · rintro ⟨x, mem, p⟩
      have w : Walk G s i 0 := by
        induction p with
        | root => exact .root mem
        | step _ edge ih => exact .zero ih edge
      obtain ⟨t, _, eq⟩ := valid.2 i _ w
      exact ⟨_, eq⟩

variable {a : Row n} {inv : Fin n → Fin n} {s : List (Fin n)} {p : Fin n → Bool}

theorem dual_path (dual : paired a inv) {x y : Fin n} (w : Path a x y) :
    Path a (inv y) (inv x) := by
  induction w with
  | root => exact .root
  | step _ e ih => exact (Path.step .root (dual.2 _ _ e)).append ih

def Under (a : Row n) (inv : Fin n → Fin n) (s : List (Fin n)) (p : Fin n → Bool) :=
  Model a inv p ∧ ∀ x ∈ s, p x = true

theorem consequence_true (h : Under a inv s p) (i : Fin n)
    (seen : (consequences a s).value i) : p i = true := by
  obtain ⟨x, mem, w⟩ := ((consequences_spec a s).2 i).mp seen
  exact propagate h.1 w (h.2 x mem)

/-- Keep the initial value outside the reachable literals and their
complements. A path from an assumption to another's complement prevents
every extension, including when the assumptions coincide. -/
def extendModel (a : Row n) (inv : Fin n → Fin n) (p : Fin n → Bool) (s : List (Fin n)) :=
  (consequences a s).map fun t =>
    if ∀ x ∈ s, t (inv x) = false then
      some (cache fun i => t i || (!t (inv i) && p i))
    else none

theorem extendModel_success (dual : paired a inv) (valid : Model a inv p)
    {q : Fin n → Bool} (result : (extendModel a inv p s).value = some q) :
    Under a inv s q ∧ ∀ i, q i ≠ p i → ∀ r, Under a inv s r → r i = q i := by
  let t := (consequences a s).value
  have seen (i : Fin n) : t i ↔ ∃ x ∈ s, Path a x i := (consequences_spec a s).2 i
  have step (i j : Fin n) (e : j ∈ a i) (hi : t i) : t j := by
    obtain ⟨x, mem, w⟩ := (seen i).mp hi
    exact (seen j).mpr ⟨x, mem, .step w e⟩
  change (if ∀ x ∈ s, t (inv x) = false then
      some (cache fun i => t i || (!t (inv i) && p i)) else none) = some q at result
  split at result
  next ok =>
    obtain rfl := Option.some.inj result
    have disjoint (i : Fin n) (hi : t i) (hneg : t (inv i)) : False := by
      obtain ⟨x, hx, xi⟩ := (seen i).mp hi
      obtain ⟨y, hy, yi⟩ := (seen _).mp hneg
      exact Bool.eq_false_iff.mp (ok x hx) ((seen _).mpr ⟨y, hy, yi.append (dual_path dual xi)⟩)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      have excl := disjoint i
      simp only [cache_at, dual.1, valid.1]
      cases hi : t i <;> cases hj : t (inv i) <;> simp_all
    · intro i j e
      simp only [cache_at, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
      rintro (hi | ⟨absent, yes⟩)
      · exact .inl (step i j e hi)
      · exact .inr ⟨Bool.eq_false_iff.mpr fun hit =>
          Bool.eq_false_iff.mp absent (step _ _ (dual.2 i j e) hit), valid.2 i j e yes⟩
    · intro x mem
      have hit := (seen x).mpr ⟨_, mem, .root⟩
      simp [hit]
    · intro i changed r extension
      by_cases hi : t i
      · simpa [hi] using consequence_true extension i hi
      by_cases hj : t (inv i)
      · have no := consequence_true extension _ hj
        rw [extension.1.1] at no
        simpa [hi, hj] using no
      · exact False.elim (changed (by simp [hi, hj]))
  next => contradiction

/-- The extension changes only bits on which all compatible models
agree. The rejection witness is a pair of assumptions linked by a path
to the second assumption's complement. -/
theorem extendModel_spec (dual : paired a inv) (valid : Model a inv p) (s : List (Fin n)) :
    let z := extendModel a inv p s
    z.cost = s.length + (∑ i, if (consequences a s).value i then (a i).length else 0) ∧
    (∀ q, z.value = some q → Under a inv s q ∧
      ∀ i, q i ≠ p i → ∀ r, Under a inv s r → r i = q i) ∧
    (z.value = none ↔ ¬∃ q, Under a inv s q) ∧
    (z.value = none ↔ ∃ x ∈ s, ∃ y ∈ s, Path a x (inv y)) := by
  have failure : (extendModel a inv p s).value = none ↔ ∃ x ∈ s, ∃ y ∈ s, Path a x (inv y) := by
    simp [extendModel, Measured.map, (consequences_spec a s).2]
    constructor <;> rintro ⟨x, hx, y, hy, w⟩ <;> exact ⟨y, hy, x, hx, w⟩
  refine ⟨(consequences_spec a s).1, fun q => extendModel_success dual valid, ?_, failure⟩
  constructor
  · intro failed
    obtain ⟨x, hx, y, hy, w⟩ := failure.mp failed
    rintro ⟨q, h⟩
    have no := propagate h.1 w (h.2 x hx)
    simp [h.1.1, h.2 y hy] at no
  · intro none
    cases eq : (extendModel a inv p s).value with
    | none => rfl
    | some q => exact (none ⟨q, (extendModel_success dual valid eq).1⟩).elim

/-- Among models satisfying the assumptions, the returned assignment is
the unique one minimizing Hamming distance to the initial model. -/
theorem extendModel_nearest (dual : paired a inv) (valid : Model a inv p)
    {q : Fin n → Bool} (result : (extendModel a inv p s).value = some q)
    (r : Fin n → Bool) (compatible : Under a inv s r) (ne : r ≠ q) :
    (Finset.univ.filter fun i => q i ≠ p i).card <
      (Finset.univ.filter fun i => r i ≠ p i).card := by
  have changed := (extendModel_success dual valid result).2
  apply Finset.card_lt_card
  constructor
  · intro i hi
    obtain ⟨mem, diff⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨mem, (changed i diff r compatible).symm ▸ diff⟩
  · intro sub
    apply ne
    funext i
    by_cases diff : q i ≠ p i
    · exact changed i diff r compatible
    · have eq : r i = p i := by
        by_contra flip
        exact diff (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, flip⟩))).2
      exact eq.trans (not_not.mp diff).symm

/-- A literal is forced false precisely when it implies its complement,
provided the implication graph has a model. -/
theorem forced_false (dual : paired a inv) (sat : ∃ p, Model a inv p) (x : Fin n) :
    (∀ p, Model a inv p → p x = false) ↔ Path a x (inv x) := by
  obtain ⟨p, h⟩ := sat
  obtain ⟨_, _, no, witness⟩ := extendModel_spec dual h [x]
  have iff := no.symm.trans witness
  simpa [Under] using iff

theorem literal_forced_false (f : Formula n) (ok : ∃ p, Holds f p) (x : Fin (n+n)) :
    (∀ p, Holds f p → bit p x = false) ↔ Path (implication f) x (opposite x) := by
  obtain ⟨p, hp⟩ := ok
  rw [← forced_false (dual_edges f) ⟨_, (holds_iff _ _).mp hp⟩]
  constructor
  · intro forced q h
    have hx := forced _ (restrict_model h)
    obtain ⟨i, rfl | rfl⟩ := halves x
    · exact (bit_lo _ i).symm.trans hx
    · rw [bit_hi] at hx
      simpa using (h.1 (lo i)).trans hx
  · intro forced v h
    exact forced _ ((holds_iff f v).mp h)

theorem literal_forced_true (f : Formula n) (ok : ∃ p, Holds f p) (x : Fin (n+n)) :
    (∀ p, Holds f p → bit p x = true) ↔ Path (implication f) (opposite x) x := by
  simpa using literal_forced_false f ok (opposite x)

end AlgorithmAnalysis.Postorder
