module
public import AlgorithmAnalysis.Graphs.Flow.EdmondsKarp
public import Mathlib.Algebra.BigOperators.Fin

/-! # Maximum bipartite matchings, minimum covers and Hall witnesses -/

@[expose] public section
namespace AlgorithmAnalysis.Bipartite
open Finset
variable {n m : ℕ}
abbrev Board (n m : ℕ) := Fin n → Fin m → Bool
abbrev Cover (n m : ℕ) := (Fin n → Bool) × (Fin m → Bool)

def One (x : Bool) : ℕ := if x then 1 else 0
def Valid (g a : Board n m) :=
  (∀ x y, a x y → g x y) ∧ (∀ x, ∑ y, One (a x y) ≤ 1) ∧ ∀ y, ∑ x, One (a x y) ≤ 1
def Covers (g : Board n m) (c : Cover n m) :=
  ∀ x y, g x y → c.1 x = true ∨ c.2 y = true
def count (a : Board n m) := ∑ x, ∑ y, One (a x y)
def size (a : Cover n m) := (∑ x, One (a.1 x)) + ∑ y, One (a.2 y)

theorem weak {g a : Board n m} {c : Cover n m} (h : Valid g a) (k : Covers g c) :
    count a ≤ size c := by
  have charge {k : ℕ} (f : Fin k → Bool) (u : Bool) (le : ∑ i, One (f i) ≤ 1) :
      ∑ i, One (f i) * One u ≤ One u := by
    rw [← sum_mul]
    exact (Nat.mul_le_mul_right _ le).trans_eq (one_mul _)
  calc
    count a ≤ ∑ x, ∑ y, (One (a x y) * One (c.1 x) + One (a x y) * One (c.2 y)) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases e : a x y
      · rcases k x y (h.1 x y e) with u | v
        · simp [One, e, u]
        · simp [One, e, v]
      · simp [One, e]
    _ ≤ size c := by
      simp only [sum_add_distrib, size]
      apply Nat.add_le_add
      · exact sum_le_sum fun x _ => charge _ _ (h.2.1 x)
      · rw [sum_comm]
        exact sum_le_sum fun y _ => charge _ _ (h.2.2 y)

theorem Valid.bound {g a : Board n m} (h : Valid g a) : count a ≤ min n m := by
  refine le_min ?_ ?_
  · simpa [count] using sum_le_sum (s := univ) fun x _ => h.2.1 x
  · rw [count, sum_comm]
    simpa using sum_le_sum (s := univ) fun y _ => h.2.2 y

def left (m : ℕ) (i : Fin n) : Fin (n+m+2) := (i.castAdd m).succ.succ
def right (n : ℕ) (j : Fin m) : Fin (n+m+2) := (Fin.natAdd n j).succ.succ

def cap (g : Board n m) : Flow.Mat (n+m+2) := fun x y =>
  if x = 0 ∧ 2 ≤ y.val ∧ y.val < n+2 then 1
  else if y = 1 ∧ n+2 ≤ x.val then 1
  else if h : 2 ≤ x.val ∧ x.val < n+2 ∧ n+2 ≤ y.val then
    if g ⟨x.val-2,by omega⟩ ⟨y.val-(n+2),by omega⟩ then (n:ℤ)+1 else 0
  else 0

def solve (g : Board n m) : Board n m × Cover n m × ℕ :=
  let (r,k) := Flow.shortestFlow (cap g) 0 1
  (fun i j => decide (0 < r.f (left m i) (right n j)),
    (fun i => !r.side (left m i),fun j => r.side (right n j)),k)

namespace Network

variable {g : Board n m} {f : Flow.Mat (n+m+2)} {s : Flow.Side (n+m+2)}

theorem sum_vertices (p : Fin (n+m+2) → ℤ) :
    ∑ v, p v = p 0 + (p 1 + ((∑ i, p (left m i)) + ∑ j, p (right n j))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add, Fin.succ_zero_eq_one]
  rfl

theorem nonneg (g : Board n m) (x y) : 0 ≤ cap g x y := by
  unfold cap
  split_ifs <;> omega

@[simp] theorem to_source (g : Board n m) (x) : cap g x 0 = 0 := by
  simp [cap]

@[simp] theorem from_sink (g : Board n m) (x) : cap g 1 x = 0 := by
  simp [cap, Fin.ext_iff]

@[simp] theorem source_sink (g : Board n m) : cap g 0 1 = 0 := by simp [cap]

@[simp] theorem source_left (g : Board n m) (i) : cap g 0 (left m i) = 1 := by
  simp [cap, left]

@[simp] theorem source_right (g : Board n m) (j) : cap g 0 (right n j) = 0 := by
  simp [cap, right, Fin.ext_iff]

@[simp] theorem left_sink (g : Board n m) (i) : cap g (left m i) 1 = 0 := by
  simp [cap, left, Fin.ext_iff]

@[simp] theorem right_sink (g : Board n m) (j) : cap g (right n j) 1 = 1 := by
  simp [cap, right, Fin.ext_iff]

@[simp] theorem left_left (g : Board n m) (i j) : cap g (left m i) (left m j) = 0 := by
  simp [cap, left, Fin.ext_iff]

@[simp] theorem right_right (g : Board n m) (i j) : cap g (right n i) (right n j) = 0 := by
  simp [cap, right, Fin.ext_iff]

@[simp] theorem right_left (g : Board n m) (j i) : cap g (right n j) (left m i) = 0 := by
  simp [cap, left, right, Fin.ext_iff]

@[simp] theorem left_right (g : Board n m) (i j) :
    cap g (left m i) (right n j) = if g i j then (n : ℤ) + 1 else 0 := by
  simp [cap, left, right, Fin.ext_iff]

variable (F : Flow.Feasible (cap g) 0 1 f)

include F

theorem absent (x y) (e : cap g x y = 0) (d : cap g y x = 0) : f x y = 0 := by
  have u := F.1 x y
  have v := F.1 y x
  omega

theorem middle_nonneg (i : Fin n) (j : Fin m) : 0 ≤ f (left m i) (right n j) := by
  have u := F.1 (left m i) (right n j)
  have v := (F.1 (right n j) (left m i)).2
  rw [right_left] at v
  omega

theorem row (i : Fin n) :
    ∑ j, f (left m i) (right n j) = f 0 (left m i) := by
  have h := F.2 (left m i) (by simp [left, Fin.ext_iff]) (by simp [left, Fin.ext_iff])
  have ll (j : Fin n) := absent F (left m i) (left m j) (by simp) (by simp)
  have lt := absent F (left m i) 1 (by simp) (by simp)
  rw [Flow.div, sum_vertices, (F.1 _ 0).1] at h
  simp only [ll, lt, sum_const_zero, zero_add] at h
  omega

theorem column (j : Fin m) :
    ∑ i, f (left m i) (right n j) = f (right n j) 1 := by
  have h := F.2 (right n j) (by simp [right, Fin.ext_iff]) (by simp [right, Fin.ext_iff])
  have rr (k : Fin m) := absent F (right n j) (right n k) (by simp) (by simp)
  have rs := absent F (right n j) 0 (by simp) (by simp)
  have rl (i : Fin n) := (F.1 (right n j) (left m i)).1
  rw [Flow.div, sum_vertices] at h
  simp only [rr, rs, rl, sum_const_zero, zero_add, add_zero, sum_neg_distrib] at h
  omega

theorem flow_value : Flow.div f 0 = ∑ i, f 0 (left m i) := by
  have ss := absent F 0 0 (by simp) (by simp)
  have st := absent F 0 1 (by simp) (by simp)
  have sr (j : Fin m) := absent F 0 (right n j) (by simp) (by simp)
  rw [Flow.div, sum_vertices]
  simp [ss, st, sr]

def picks (f : Flow.Mat (n+m+2)) : Board n m :=
  fun i j => decide (0 < f (left m i) (right n j))

def labels (s : Flow.Side (n+m+2)) : Cover n m :=
  (fun i => !s (left m i), fun j => s (right n j))

/-- Conservation and the source capacity bound each integral middle flow
by one even though the middle arcs have larger capacities. -/
theorem unit (i : Fin n) (j : Fin m) :
    (One (picks f i j) : ℤ) = f (left m i) (right n j) := by
  have nonneg := middle_nonneg F i j
  have upper := single_le_sum (fun k _ => middle_nonneg F i k) (mem_univ j)
  rw [row F] at upper
  have c := (F.1 0 (left m i)).2
  rw [source_left] at c
  simp only [One, picks, decide_eq_true_eq]
  split <;> omega

theorem valid : Valid g (picks f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    have pos := of_decide_eq_true h
    have le := (F.1 (left m i) (right n j)).2
    rw [left_right] at le
    split at le
    next e => exact e
    next => omega
  · intro i
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum, unit F, row F, Nat.cast_one]
    exact (F.1 0 (left m i)).2.trans_eq (source_left g i)
  · intro j
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum, unit F, column F, Nat.cast_one]
    exact (F.1 (right n j) 1).2.trans_eq (right_sink g j)

theorem count_eq : (count (picks f) : ℤ) = Flow.div f 0 := by
  simp only [count, Nat.cast_sum, unit F, row F, flow_value F]

omit F

/-- Any crossing edge between the parts would cost more than a matching
can send out of the source. -/
theorem covers (bound : Flow.cut (cap g) s ≤ n) : Covers g (labels s) := by
  intro i j edge
  by_contra! bad
  simp [labels] at bad
  let w (x y) := if s x && !s y then cap g x y else 0
  have pos (x y) : 0 ≤ w x y := by
    unfold w
    split
    · exact nonneg _ _ _
    · exact le_rfl
  have le : w (left m i) (right n j) ≤ Flow.cut (cap g) s :=
    (single_le_sum (fun y _ => pos (left m i) y) (mem_univ (right n j))).trans
      (single_le_sum (fun x _ => sum_nonneg fun y _ => pos x y) (mem_univ (left m i)))
  simp [w, bad.1, bad.2, edge] at le
  omega

theorem cut_size (sep : Flow.Sep 0 1 s) (cover : Covers g (labels s)) :
    Flow.cut (cap g) s = (size (labels s) : ℤ) := by
  have noMiddle (i : Fin n) (j : Fin m) :
      (if s (left m i) && !s (right n j) then cap g (left m i) (right n j) else 0) = 0 := by
    rw [left_right]
    split
    next h =>
      split
      next e =>
        have he := cover i j e
        simp [labels] at he h
        simp [h.1, h.2] at he
      next => rfl
    next => rfl
  unfold Flow.cut
  simp only [sum_vertices, noMiddle, to_source, from_sink, source_sink, source_left,
    source_right, left_sink, right_sink, left_left, right_right, right_left]
  have one (b : Bool) : (One b : ℤ) = if b then 1 else 0 := by cases b <;> simp [One]
  simp only [size, labels, Nat.cast_sum, Nat.cast_add, one]
  simp [sep.1, sep.2]

end Network

/-- Kőnig's equality with matching and cover witnesses. The event count is
the number of successful shortest-path augmentations. -/
theorem solve_spec (g : Board n m) :
    let (a,c,k) := solve g
    Valid g a ∧ Covers g c ∧ count a = size c ∧
    (∀ b, Valid g b → count b ≤ count a) ∧ (∀ d, Covers g d → size c ≤ size d) ∧
    k ≤ count a ∧ count a ≤ min n m := by
  let z := Flow.shortestFlow (cap g) 0 1
  let a := Network.picks z.1.f
  let c := Network.labels z.1.side
  have st : (0 : Fin (n+m+2)) ≠ 1 := by simp
  obtain ⟨⟨feasible, sep, tight, _, _⟩, cost⟩ := Flow.edmonds_karp (Network.nonneg g) st
  have valid : Valid g a := Network.valid feasible
  have eq : (count a : ℤ) = Flow.cut (cap g) z.1.side :=
    (Network.count_eq feasible).trans tight
  have limit : count a ≤ n := valid.bound.trans (min_le_left _ _)
  have cover : Covers g c :=
    Network.covers (eq.ge.trans (Int.ofNat_le.mpr limit))
  have e : count a = size c := Int.ofNat_inj.mp (eq.trans (Network.cut_size sep cover))
  have steps : z.2 ≤ (Flow.cut (cap g) z.1.side).toNat := cost.trans (min_le_right _ _)
  rw [← eq, Int.toNat_natCast] at steps
  exact ⟨valid, cover, e, fun _ b => (weak b cover).trans_eq e.symm,
    fun _ d => e.ge.trans (weak valid d), steps, valid.bound⟩

/-! ## Unit-capacity source arcs -/

namespace Network
open Flow

variable {d : ℕ} {c f : Mat d} {s t x : Fin d}

/-- A nonempty shortest augmentation includes an arc out of the source.
That arc limits the whole augmentation to one unit. -/
theorem route_bound (unit : ∀ i, c s i ≤ 1) (back : ∀ i, c i s = 0)
    (F : Feasible c s t f) {k : ℕ} (level : dist c f s x = k + 1) (bound : k + 1 < d)
    (limit : ℤ) : (route c f (dist c f s) (k + 1) x limit).1 ≤ 1 := by
  induction k generalizing x limit with
  | zero =>
    obtain ⟨pred, _⟩ := good_pred level bound
    have eq := zero_level pred
    have p := (F.1 s x).1
    have q := (F.1 x s).2.trans_eq (back x)
    have u := unit x
    simp only [route, eq]
    omega
  | succ k ih =>
    have pred := (good_pred level bound).1
    rw [route]
    exact ih pred (by omega) _

theorem advance_unit (unit : ∀ i, c s i ≤ 1) (back : ∀ i, c i s = 0)
    (F : Feasible c s t f) (st : s ≠ t) (u : dist c f s t < d) :
    Flow.div (advance c f s t) s = Flow.div f s + 1 := by
  have sep : Flow.Sep s t (fun i => i == s) := by simp [Flow.Sep, st.symm]
  have pos : 0 < delta c f s := by unfold delta; have := duality F sep; omega
  let z := route c f (dist c f s) (dist c f s t) t (delta c f s)
  have step : Progress c f (dist c f s) s t (delta c f s) z.1 z.2 := route_spec F rfl u pos
  have atMost : z.1 ≤ 1 := by
    unfold z
    cases eq : dist c f s t with
    | zero => exact (st (zero_level eq).symm).elim
    | succ k => exact route_bound unit back F eq (eq ▸ u) _
  have w : z.1 = 1 := by have := step.pos; omega
  have eq : advance c f s t = z.2 := by simp [advance, z]
  rw [eq, step.bal]
  simp [st, w]

/-- For integral networks with unit arcs out of the source and no incoming
arcs, the gain in flow value equals the count of augmentations. -/
theorem search_exact (unit : ∀ i, c s i ≤ 1) (back : ∀ i, c i s = 0)
    (F : Feasible c s t f) (st : s ≠ t) (fuel : ℕ) :
    let z := search c s t fuel f
    Flow.div z.1.f s = Flow.div f s + (z.2 : ℤ) := by
  induction fuel generalizing f with
  | zero => simp [search, answer]
  | succ k ih =>
    rw [search]
    split
    next e =>
      have next := ih (step F st e).1
      have gain := advance_unit unit back F st e
      dsimp only at next ⊢
      omega
    next => simp [answer]

end Network

/-- Each successful augmentation increases the matching size by one. -/
theorem solve_exact (g : Board n m) : (solve g).2.2 = count (solve g).1 := by
  let f : Flow.Mat (n+m+2) := fun _ _ => 0
  have feasible : Flow.Feasible (cap g) 0 1 f :=
    by simp [f, Flow.Feasible, Flow.div, Network.nonneg]
  have unit (i) : cap g 0 i ≤ 1 := by simp [cap]; split_ifs <;> omega
  have st : (0 : Fin (n+m+2)) ≠ 1 := by simp
  have final := (Flow.edmonds_karp (Network.nonneg g) st).1.1
  have amount : (count (solve g).1 : ℤ) = Flow.div (Flow.shortestFlow (cap g) 0 1).1.f 0 :=
    Network.count_eq final
  have gain := Network.search_exact unit (Network.to_source g) feasible st (Flow.budget (cap g) 0 1)
  have zero : Flow.div f 0 = 0 := by simp [Flow.div, f]
  apply Int.ofNat_inj.mp
  exact ((amount.trans gain).trans (by rw [zero, zero_add]; rfl)).symm

/-- Right vertices adjacent to a subset of the left part. -/
def neighbors (g : Board n m) (X : Finset (Fin n)) :=
  univ.filter fun y => ∃ x ∈ X, g x y

theorem mem_neighbors {g : Board n m} {X : Finset (Fin n)} {y : Fin m} :
    y ∈ neighbors g X ↔ ∃ x ∈ X, g x y := by simp [neighbors]

/-- The complement of a set and its neighborhood cover every edge. -/
theorem neighbor_bound {g a : Board n m} (valid : Valid g a) (X : Finset (Fin n)) :
    count a + X.card ≤ n + (neighbors g X).card := by
  let c : Cover n m := (fun x => decide (x ∉ X), fun y => decide (y ∈ neighbors g X))
  have cover : Covers g c := by
    intro x y e
    by_cases h : x ∈ X
    · exact .inr (decide_eq_true (mem_neighbors.mpr ⟨x, h, e⟩))
    · exact .inl (decide_eq_true h)
  have eq : size c = (univ \ X).card + (neighbors g X).card := by
    have left : univ.filter (fun i => i ∉ X) = univ \ X := by ext; simp
    simp only [size, c, One, decide_eq_true_eq, ← card_filter, left,
      filter_mem_eq_inter, univ_inter]
  have bound := (weak valid cover).trans_eq eq
  have total := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ, Fintype.card_fin] at total
  omega

/-- Left vertices on the source side of the minimum cut. -/
def outside (c : Cover n m) := univ.filter fun x => ¬ c.1 x

def witness (g : Board n m) := outside (solve g).2.1

/-- The right part of the minimum cover is exactly the neighborhood of
the returned left set. Its deficiency equals the matching shortfall. -/
theorem hall_deficiency (g : Board n m) :
    let X := witness g
    neighbors g X = univ.filter (fun y => (solve g).2.1.2 y) ∧
    count (solve g).1 + X.card = n + (neighbors g X).card ∧
    X.card - (neighbors g X).card = n - count (solve g).1 ∧
    ∀ Y, Y.card - (neighbors g Y).card ≤ X.card - (neighbors g X).card := by
  intro X
  let a := (solve g).1
  let c := (solve g).2.1
  let R := univ.filter fun y => c.2 y
  let L := univ.filter fun x => c.1 x
  obtain ⟨valid, cover, eq, _⟩ := solve_spec g
  have sub : neighbors g X ⊆ R := by
    intro y hy
    obtain ⟨x, hx, e⟩ := mem_neighbors.mp hy
    have ne : ¬ c.1 x := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (cover x y e).resolve_left ne⟩
  have byCover : count a = L.card + R.card := by
    rw [show count a = size c from eq]
    simp only [L, R, size, One, card_filter]
  have split : L.card + X.card = n := by
    exact (card_filter_add_card_filter_not (s := univ) fun x => c.1 x).trans
      (card_univ.trans (Fintype.card_fin n))
  have bound : count a + X.card ≤ n + (neighbors g X).card := neighbor_bound valid X
  have same : neighbors g X = R := eq_of_subset_of_card_le sub (by omega)
  have equal : count a + X.card = n + (neighbors g X).card := by rw [same]; omega
  change _ ∧ count a + X.card = _ ∧ _ = n - count a ∧ _
  refine ⟨same, equal, by omega, ?_⟩
  intro Y
  have b : count a + Y.card ≤ n + (neighbors g Y).card := neighbor_bound valid Y
  omega

theorem hall_witness (g : Board n m) (h : count (solve g).1 ≠ n) :
    (neighbors g (witness g)).card < (witness g).card := by
  have le : count (solve g).1 ≤ n := (solve_spec g).1.bound.trans (min_le_left _ _)
  have eq := (hall_deficiency g).2.1
  omega

theorem hall_iff (g : Board n m) :
    count (solve g).1 = n ↔ ∀ X, X.card ≤ (neighbors g X).card := by
  constructor
  · intro h X
    have b : count (solve g).1 + X.card ≤ n + (neighbors g X).card :=
      neighbor_bound (solve_spec g).1 X
    omega
  · intro h
    by_contra fail
    exact (hall_witness g fail).not_ge (h _)

theorem Valid.find {g a : Board n m} (v : Valid g a) (h : count a = n) (i : Fin n) :
    ((List.finRange m).find? (a i)).isSome := by
  have full : ∑ x, ∑ y, One (a x y) = ∑ _ : Fin n, 1 := h.trans (by simp)
  have row := (sum_eq_sum_iff_of_le (fun x _ => v.2.1 x)).mp full i (mem_univ _)
  apply Option.isSome_iff_ne_none.mpr
  intro miss
  have empty : ∀ y, a i y = false := fun y => Bool.not_eq_true _ ▸
    List.find?_eq_none.mp miss y (List.mem_finRange _)
  simp [empty, One] at row

/-- Read the unique selected partner in each row of a left-saturating matching. -/
def assignment {g a : Board n m} (v : Valid g a) (h : count a = n) : Fin n → Fin m :=
  fun i => ((List.finRange m).find? (a i)).get (v.find h i)

def Represents (g : Board n m) (f : Fin n → Fin m) :=
  Function.Injective f ∧ ∀ i, g i (f i)

theorem assignment_spec {g a : Board n m} (v : Valid g a) (h : count a = n) :
    Represents g (assignment v h) := by
  have chosen (i) : a i (assignment v h i) :=
    List.find?_some (Option.some_get (v.find h i)).symm
  refine ⟨?_, fun i => v.1 _ _ (chosen i)⟩
  intro i j eq
  have col : (univ.filter fun x => a x (assignment v h j)).card ≤ 1 := by
    rw [card_filter]
    exact v.2.2 _
  exact card_le_one.mp col i (mem_filter.mpr ⟨mem_univ _, eq ▸ chosen i⟩)
    j (mem_filter.mpr ⟨mem_univ _, chosen j⟩)

/-- Hall's marriage criterion for a rectangular board. -/
theorem marriage (g : Board n m) :
    (∃ f, Represents g f) ↔ ∀ X, X.card ≤ (neighbors g X).card := by
  constructor
  · rintro ⟨f, inj, edge⟩ X
    have sub : X.image f ⊆ neighbors g X := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_neighbors.mpr ⟨i, hi, edge i⟩
    exact (card_image_of_injective X inj).ge.trans (card_le_card sub)
  · intro hall
    exact ⟨_, assignment_spec (solve_spec g).1 ((hall_iff g).mpr hall)⟩

/-- Return an injective assignment or a left set with too few neighbors. -/
def hall (g : Board n m) :
    {f // Represents g f} ⊕ {X // (neighbors g X).card < X.card} :=
  let z := solve g
  if h : count z.1 = n then
    let v : Valid g z.1 := (solve_spec g).1
    .inl ⟨assignment v h, assignment_spec v h⟩
  else
    .inr ⟨outside z.2.1, hall_witness g h⟩

end AlgorithmAnalysis.Bipartite
