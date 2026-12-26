module
public import Mathlib.Data.Nat.Log
public import AlgorithmAnalysis.Graphs.Forests.Kruskal
public import AlgorithmAnalysis.Core.Cost

/-!
# Disjoint sets and Kruskal's algorithm

Union links a tree to another tree of at least its size. Stored sizes
at least double along every strict parent step.
The event counter charges reads of parent pointers during representative
lookup, including the final read at the root.
-/

@[expose] public section
namespace AlgorithmAnalysis.Disjoint
variable {V : Type} [Fintype V] [DecidableEq V]

structure Table (V : Type) where
  parent : V → V
  size : V → ℕ

inductive Read | parent

def empty (V : Type) : Table V := ⟨id, fun _ => 1⟩

def follow (t : Table V) : ℕ → V → Measured Read V
  | 0, x => Measured.pure x
  | k + 1, x =>
    (Measured.mk (t.parent x) 1).bind fun y =>
      if y = x then Measured.pure y else follow t k y

def find (t : Table V) := follow t (1 + Nat.log 2 (Fintype.card V))

def link (t : Table V) (a b : V) : Table V :=
  ⟨Function.update t.parent a b, Function.update t.size b (t.size a + t.size b)⟩

def unite (t : Table V) (x y : V) : Measured Read (Table V × Bool) :=
  (find t x).bind fun a =>
    (find t y).map fun b =>
      if a = b then (t, false) else
      if t.size a ≤ t.size b then (link t a b, true) else (link t b a, true)

def stream : List (V × V) → Table V → Measured Read (Table V)
  | [], t => Measured.pure t
  | (x, y) :: es, t => (unite t x y).bind fun z => stream es z.1

def Connected (es : List (V × V)) (x y : V) :=
  Relation.EqvGen (fun i j => (i, j) ∈ es) x y

open Finset

def fibre (f : V → V) (x : V) := univ.filter (fun i => f i = x)

/-- The labels are ghost data. A root records the current size of its
component. A nonroot retains its size from the last time it was a root. -/
structure Valid (t : Table V) (f : V → V) : Prop where
  root : ∀ i, t.parent i = i ↔ f i = i
  same : ∀ i, f (t.parent i) = f i
  fixed : ∀ i, f (f i) = f i
  positive : ∀ i, 0 < t.size i
  bounded : ∀ i, t.size i ≤ Fintype.card V
  growth : ∀ i, t.parent i ≠ i → 2 * t.size i ≤ t.size (t.parent i)
  counts : ∀ i, f i = i → t.size i = (fibre f i).card

variable {t : Table V} {f : V → V}

theorem valid_empty (V : Type) [Fintype V] [DecidableEq V] : Valid (empty V) id := by
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  · intro i h
    exact (h rfl).elim
  · intro i _
    have eq : fibre id i = {i} := by ext; simp [fibre]
    simp [empty, eq]

/-- Each strict parent step spends one unit of fuel and at least
doubles the size. -/
theorem Valid.step (H : Valid t f) (x : V) (k : ℕ) (ne : t.parent x ≠ x)
    (fuel : Fintype.card V < 2 ^ (k + 1) * t.size x) :
    Fintype.card V < 2 ^ k * t.size (t.parent x) := by
  rw [pow_succ, Nat.mul_assoc] at fuel
  exact fuel.trans_le (Nat.mul_le_mul_left _ (H.growth x ne))

theorem Valid.fuel (H : Valid t f) (x : V) :
    Fintype.card V < 2 ^ (1 + Nat.log 2 (Fintype.card V)) * t.size x := by
  rw [Nat.add_comm 1]
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
  exact Nat.le_mul_of_pos_right _ (H.positive x)

theorem Valid.follow_spec (H : Valid t f) (x : V) (k : ℕ)
    (fuel : Fintype.card V < 2 ^ k * t.size x) :
    let z := follow t k x
    z.value = f x ∧ z.cost ≤ k ∧ t.size x ≤ t.size (f x) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at fuel
    exact (fuel.not_ge (H.bounded x)).elim
  | succ k ih =>
    simp only [follow, Measured.bind]
    by_cases e : t.parent x = x
    · simp [e, (H.root x).mp e, Measured.pure]
    obtain ⟨eq, le, bound⟩ := ih _ (H.step x k e fuel)
    rw [H.same] at eq bound
    have := H.growth x e
    simp only [e, ↓reduceIte, eq, true_and]
    constructor <;> omega

theorem Valid.find_spec (H : Valid t f) (x : V) :
    (find t x).Ensures (1 + Nat.log 2 (Fintype.card V)) (fun y => y = f x ∧ t.parent y = y) := by
  obtain ⟨eq, le, _⟩ := H.follow_spec x _ (H.fuel x)
  exact ⟨le, eq, by unfold find; rw [eq]; exact (H.root _).mpr (H.fixed _)⟩

theorem Valid.find_eq (H : Valid t f) (x : V) : (find t x).value = f x :=
  (H.find_spec x).2.1

theorem Valid.depth_bound (H : Valid t f) (x : V) (k : ℕ)
    (fuel : Fintype.card V < 2 ^ k * t.size x) :
    let r := follow t k x
    0 < r.cost ∧ 2 ^ (r.cost - 1) * t.size x ≤ t.size (f x) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at fuel
    exact (fuel.not_ge (H.bounded x)).elim
  | succ k ih =>
    simp only [follow, Measured.bind]
    by_cases e : t.parent x = x
    · simp [e, (H.root x).mp e, Measured.pure]
    obtain ⟨pos, bound⟩ := ih _ (H.step x k e fuel)
    rw [H.same] at bound
    simp only [e, ↓reduceIte, Nat.add_comm 1, Nat.add_sub_cancel]
    refine ⟨by omega, ?_⟩
    apply le_trans _ bound
    have step := Nat.mul_le_mul_left (2 ^ ((follow t k (t.parent x)).cost - 1)) (H.growth x e)
    rw [← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel pos] at step
    exact step

/-- A lookup depends only on the size of the queried component, even
when the vertex set is much larger. -/
theorem Valid.component_bound (H : Valid t f) (x : V) :
    (find t x).cost ≤ 1 + Nat.log 2 (fibre f (f x)).card := by
  obtain ⟨_, bound⟩ := H.depth_bound x _ (H.fuel x)
  rw [H.counts _ (H.fixed x)] at bound
  have le := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.le_mul_of_pos_right _ (H.positive x)).trans bound)
  unfold find
  omega

/-- Relabel the component rooted at a as part of the component rooted at b. -/
def relabel (f : V → V) (a b i : V) := if f i = a then b else f i

omit [Fintype V] in
theorem relabel_fixed {a b i : V} (ne : a ≠ b) (hb : f b = b) :
    relabel f a b i = i ↔ f i = i ∧ i ≠ a := by
  unfold relabel
  split <;> grind

theorem fibre_relabel {a b : V} (ne : a ≠ b) :
    (fibre (relabel f a b) b).card = (fibre f a).card + (fibre f b).card := by
  have eq : fibre (relabel f a b) b = fibre f a ∪ fibre f b := by
    ext i
    simp [fibre, relabel]
    tauto
  rw [eq]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro i h k
  exact ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

theorem Valid.link_valid (H : Valid t f) {a b : V} (ha : f a = a) (hb : f b = b)
    (ne : a ≠ b) (small : t.size a ≤ t.size b) :
    Valid (link t a b) (relabel f a b) := by
  have count : t.size a + t.size b = (fibre (relabel f a b) b).card := by
    rw [H.counts _ ha, H.counts _ hb, fibre_relabel ne]
  have bigger (i : V) : t.size i ≤ (link t a b).size i := by
    by_cases hi : i = b
    · subst i; simp [link]
    simp [link, hi]
  constructor
  · intro i
    rw [relabel_fixed ne hb]
    by_cases hi : i = a
    · subst i; simp [link, ne.symm]
    simp [link, hi, H.root]
  · intro i
    by_cases hi : i = a
    · subst i; simp [link, relabel, hb, ha]
    simp [link, hi, relabel, H.same]
  · intro i
    rw [relabel_fixed ne hb]
    simp only [relabel]
    split
    · exact ⟨hb, ne.symm⟩
    next h => exact ⟨H.fixed _, h⟩
  · intro i
    exact (H.positive i).trans_le (bigger i)
  · intro i
    by_cases hi : i = b
    · subst i
      simp only [link, Function.update_self, count]
      exact card_le_univ _
    simpa [link, hi] using H.bounded i
  · intro i hi
    by_cases ia : i = a
    · subst i
      simp only [link, Function.update_self, Function.update_of_ne ne]
      omega
    have h : t.parent i ≠ i := by simpa [link, ia] using hi
    have ib : i ≠ b := fun eq => h ((H.root i).mpr (eq.symm ▸ hb))
    simpa [link, ia, ib] using (H.growth i h).trans (bigger _)
  · intro i hi
    obtain ⟨fix, ia⟩ := (relabel_fixed ne hb).mp hi
    by_cases ib : i = b
    · subst i
      simpa [link] using count
    have eq : fibre (relabel f a b) i = fibre f i := by
      ext j
      simp only [fibre, mem_filter, mem_univ, true_and]
      unfold relabel
      split <;> grind
    simpa [link, ib, eq] using H.counts _ fix

/-- Joining two components identifies their members in both orientations. -/
def Joined (f : V → V) (x y i j : V) :=
  f i = f j ∨ (f i = f x ∧ f j = f y) ∨ (f i = f y ∧ f j = f x)

omit [Fintype V] in
theorem relabel_eq (f : V → V) (x y i j : V) :
    relabel f (f x) (f y) i = relabel f (f x) (f y) j ↔ Joined f x y i j := by
  unfold relabel Joined
  split <;> split <;> grind

omit [Fintype V] [DecidableEq V] in
theorem joined_swap (f : V → V) (x y i j : V) :
    Joined f x y i j ↔ Joined f y x i j := by
  unfold Joined
  exact or_congr_right' (fun _ => or_comm)

theorem Valid.unite_spec (H : Valid t f) (x y : V) :
    (unite t x y).Ensures (2 * (1 + Nat.log 2 (Fintype.card V))) fun z =>
      (z.2 = true ↔ f x ≠ f y) ∧
      ∃ g, Valid z.1 g ∧ ∀ i j, g i = g j ↔ Joined f x y i j := by
  have lx := (H.find_spec x).1
  have ly := (H.find_spec y).1
  simp only [unite, Measured.bind, Measured.map, Measured.Ensures, H.find_eq]
  refine ⟨by omega, ?_⟩
  split
  next eq =>
    refine ⟨by simp [eq], f, H, ?_⟩
    intro i j
    unfold Joined
    grind
  next ne =>
    split
    next le =>
      exact ⟨by simp [ne], _, H.link_valid (H.fixed x) (H.fixed y) ne le, relabel_eq f x y⟩
    next gt =>
      exact ⟨by simp [ne], _, H.link_valid (H.fixed y) (H.fixed x) (Ne.symm ne)
        (le_of_not_ge gt), fun i j => (relabel_eq f y x i j).trans (joined_swap f y x i j)⟩

/-- The output partition is the least equivalence containing the input
partition and the edges in the stream. -/
def ClosureOf (f g : V → V) (es : List (V × V)) :=
  (∀ i j, f i = f j → g i = g j) ∧
  (∀ e ∈ es, g e.1 = g e.2) ∧
  ∀ R : V → V → Prop, Equivalence R → (∀ i j, f i = f j → R i j) →
    (∀ e ∈ es, R e.1 e.2) → ∀ i j, g i = g j → R i j

omit [Fintype V] [DecidableEq V] in
theorem ClosureOf.cons {g u : V → V} {x y : V} {es : List (V × V)}
    (tail : ClosureOf u g es) (eq : ∀ i j, u i = u j ↔ Joined f x y i j) :
    ClosureOf f g ((x, y) :: es) := by
  obtain ⟨coarse, cover, least⟩ := tail
  refine ⟨fun i j h => coarse i j ((eq _ _).mpr (.inl h)), ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | inTail
    · exact coarse x y ((eq _ _).mpr (.inr (.inl ⟨rfl, rfl⟩)))
    exact cover e inTail
  · intro R equiv base edge
    have xy : R x y := edge _ List.mem_cons_self
    apply least R equiv _ (fun _ he => edge _ (List.mem_cons_of_mem _ he))
    intro i j h
    rcases (eq _ _).mp h with a | ⟨a, b⟩ | ⟨a, b⟩
    · exact base _ _ a
    · exact equiv.trans (base _ _ a) (equiv.trans xy (base _ _ b.symm))
    exact equiv.trans (base _ _ a) (equiv.trans (equiv.symm xy) (base _ _ b.symm))

theorem Valid.stream_spec (H : Valid t f) (es : List (V × V)) :
    (stream es t).Ensures (2 * es.length * (1 + Nat.log 2 (Fintype.card V))) fun z =>
      ∃ g, Valid z g ∧ ClosureOf f g es := by
  induction es generalizing t f with
  | nil =>
    refine ⟨Nat.zero_le _, f, H, fun _ _ e => e, by simp, fun _ _ base _ => base⟩
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    rw [stream, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * es.length), Nat.add_mul]
    apply (H.unite_spec x y).bind
    rintro z ⟨_, g, valid, eq⟩
    apply (ih valid).weaken le_rfl
    rintro r ⟨u, v, tail⟩
    exact ⟨u, v, tail.cons eq⟩

omit [Fintype V] [DecidableEq V] in
theorem ClosureOf.connected_iff {es : List (V × V)} (H : ClosureOf id f es) (x y : V) :
    f x = f y ↔ Connected es x y := by
  constructor
  · apply H.2.2 (Connected es) ⟨.refl, fun p => .symm _ _ p, fun p q => .trans _ _ _ p q⟩
    · rintro u v (e : u = v)
      subst v
      exact .refl _
    · exact fun e he => .rel _ _ he
  · intro h
    induction h with
    | rel i j he => exact H.2.1 (i, j) he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ p q => exact p.trans q

theorem stream_spec (es : List (V × V)) :
    (stream es (empty V)).Ensures (2 * es.length * (1 + Nat.log 2 (Fintype.card V)))
      (fun t => (∀ x y, (find t x).value = (find t y).value ↔ Connected es x y) ∧
        ∀ x, t.parent (find t x).value = (find t x).value ∧
          (find t x).cost ≤ 1 + Nat.log 2 (Fintype.card V)) := by
  apply ((valid_empty V).stream_spec es).weaken le_rfl
  rintro z ⟨f, H, h⟩
  constructor
  · intro x y
    rw [H.find_eq, H.find_eq, h.connected_iff]
  exact fun x => ⟨(H.find_spec x).2.2, (H.find_spec x).1⟩

section Kruskal
variable {n m : ℕ}

def select (G : EdgeArray n m) :
    List (Fin m) → Table (Fin n) → Measured Read (List (Fin m))
  | [], _ => Measured.pure []
  | e :: es, t =>
    (unite t (G.x e) (G.y e)).bind fun z =>
      (select G es z.1).map fun r => if z.2 then e :: r else r

/-- Agreeing on the partition suffices. The eager scan and union by
size may choose different representatives. -/
theorem Valid.select_spec (G : EdgeArray n m) (l : List (Fin m))
    {t : Table (Fin n)} {f : Forest.Lab n} (H : Valid t f) (u : Forest.Lab n)
    (agree : ∀ i j, f i = f j ↔ u i = u j) :
    (select G l t).Ensures (2 * l.length * (1 + Nat.log 2 n))
      (fun z => z = (Forest.scan G l u).2) := by
  induction l generalizing t f u with
  | nil => exact ⟨Nat.zero_le _, rfl⟩
  | cons e es ih =>
    have step := H.unite_spec (G.x e) (G.y e)
    rw [Fintype.card_fin] at step
    rw [select, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * es.length), Nat.add_mul]
    apply step.bind
    rintro z ⟨chosen, g, ok, eq⟩
    rw [Forest.scan]
    by_cases same : u (G.x e) = u (G.y e)
    · have h := (agree _ _).mpr same
      have no : ¬z.2 = true := fun b => chosen.mp b h
      have rel (i j) : g i = g j ↔ u i = u j := by
        rw [eq, ← agree]
        unfold Joined
        grind
      apply (ih ok u rel).map
      intro r hr
      simp [no, hr, same]
    · have yes := chosen.mpr (fun s => same ((agree _ _).mp s))
      have rel (i j) : g i = g j ↔ Forest.merge G u e i = Forest.merge G u e j := by
        rw [eq, joined_swap]
        simp only [Forest.merge, cache_at]
        change Joined _ _ _ _ _ ↔ relabel u (u (G.y e)) (u (G.x e)) i =
          relabel u (u (G.y e)) (u (G.x e)) j
        rw [relabel_eq]
        simp only [Joined, agree]
      apply (ih ok (Forest.merge G u e) rel).map
      intro r hr
      simp [yes, hr, same]

theorem select_eq (G : EdgeArray n m) (l : List (Fin m)) :
    (select G l (empty _)).Ensures (2 * l.length * (1 + Nat.log 2 n)) (fun z =>
      z = (Forest.scan G l id).2) :=
  Valid.select_spec G l (valid_empty _) id (fun _ _ => Iff.rfl)

/-- The representative lookups in Kruskal preserve the exact edge
sequence, including the order of ties. Sorting incurs a separate cost. -/
theorem kruskal_spec (G : EdgeArray n m) :
    (select G (Forest.ordered G) (empty _)).Ensures (2 * m * (1 + Nat.log 2 n))
      (fun z => z = Forest.kruskal G ∧ Forest.Spanning G z ∧
        ∀ q, Forest.Spans G q → ∀ w, Forest.heavy G w z ≤ Forest.heavy G w q) := by
  have h := select_eq G (Forest.ordered G)
  have length : (Forest.ordered G).length = m := by simp [Forest.ordered]
  rw [length] at h
  apply h.weaken le_rfl
  rintro z rfl
  exact ⟨rfl, Forest.minimum G⟩

end Kruskal

section Compression

/-- The vertices encountered by following parent pointers from x. -/
inductive OnPath (t : Table V) : V → V → Prop
  | here {x} : OnPath t x x
  | step {x i} (h : OnPath t (t.parent x) i) : OnPath t x i

omit [Fintype V] [DecidableEq V] in
theorem OnPath.from_root {x i : V} (h : OnPath t x i) (root : t.parent x = x) :
    i = x := by
  induction h with
  | here => rfl
  | step _ ih =>
    rw [root] at ih
    exact ih root

def shortcut (t : Table V) (x a : V) : Table V :=
  ⟨Function.update t.parent x a, t.size⟩

theorem Valid.shortcut_valid (H : Valid t f) (x : V) :
    Valid (shortcut t x (f x)) f := by
  refine ⟨?_, ?_, H.fixed, H.positive, H.bounded, ?_, H.counts⟩
  · intro i
    by_cases h : i = x
    · subst i; simp [shortcut]
    simp [shortcut, h, H.root]
  · intro i
    by_cases h : i = x
    · subst i; simp [shortcut, H.fixed]
    simp [shortcut, h, H.same]
  intro i p
  by_cases h : i = x
  · subst i
    simp only [shortcut, Function.update_self] at p ⊢
    have ne : t.parent x ≠ x := fun e => p ((H.root x).mp e)
    have bound := (H.follow_spec (t.parent x) _ (H.fuel _)).2.2
    rw [H.same] at bound
    exact (H.growth _ ne).trans bound
  simp only [shortcut, Function.update_of_ne h] at p ⊢
  exact H.growth _ p

/-- Write each traversed parent directly to the returned representative
as the recursive calls return. -/
def compressLoop (t : Table V) : ℕ → V → Measured Read (Table V × V)
  | 0, x => Measured.pure (t, x)
  | k + 1, x =>
    (Measured.mk (t.parent x) 1).bind fun y =>
      if y = x then Measured.pure (t, y)
      else (compressLoop t k y).map fun z => (shortcut z.1 x z.2, z.2)

def compress (t : Table V) := compressLoop t (1 + Nat.log 2 (Fintype.card V))

omit [Fintype V] in
theorem compressLoop_reads (t : Table V) (k : ℕ) (x : V) :
    (compressLoop t k x).cost = (follow t k x).cost := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [compressLoop, follow]
    by_cases h : t.parent x = x
    · simp [Measured.bind, Measured.pure, h]
    simp [Measured.bind, Measured.map, h, ih]

theorem compress_reads (t : Table V) (x : V) : (compress t x).cost = (find t x).cost :=
  compressLoop_reads _ _ _

def Compressed (t : Table V) (f : V → V) (x : V) (z : Table V × V) :=
  z.2 = f x ∧ Valid z.1 f ∧ z.1.size = t.size ∧
  (∀ i, OnPath t x i → z.1.parent i = f i) ∧
  (∀ i, ¬OnPath t x i → z.1.parent i = t.parent i)

theorem Valid.compressLoop_spec (H : Valid t f) (x : V) (k : ℕ)
    (fuel : Fintype.card V < 2 ^ k * t.size x) :
    Compressed t f x (compressLoop t k x).value := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at fuel
    exact (fuel.not_ge (H.bounded x)).elim
  | succ k ih =>
    simp only [compressLoop, Measured.bind]
    by_cases e : t.parent x = x
    · simp only [e, ↓reduceIte, Measured.pure]
      refine ⟨((H.root x).mp e).symm, H, rfl, ?_, fun _ _ => rfl⟩
      intro i p
      rw [p.from_root e]
      exact e.trans ((H.root x).mp e).symm
    obtain ⟨eq, valid, size, onPath, offPath⟩ := ih _ (H.step _ _ e fuel)
    rw [H.same] at eq
    simp only [e, ↓reduceIte, Measured.map, eq]
    refine ⟨rfl, valid.shortcut_valid _, size, ?_, ?_⟩
    · intro i p
      by_cases xi : i = x
      · subst i; simp [shortcut]
      simp only [shortcut, Function.update_of_ne xi]
      cases p with
      | here => exact (xi rfl).elim
      | step h => exact onPath _ h
    · intro i p
      have xi : i ≠ x := by rintro rfl; exact p .here
      simp only [shortcut, Function.update_of_ne xi]
      exact offPath i (fun h => p (.step h))

theorem Valid.compress_spec (H : Valid t f) (x : V) :
    (compress t x).Ensures (1 + Nat.log 2 (Fintype.card V)) (Compressed t f x) :=
  ⟨by rw [compress_reads]; exact (H.find_spec x).1, H.compressLoop_spec _ _ (H.fuel x)⟩

/-- An immediate lookup of any vertex on the traversed path reads at most
that vertex and its representative. -/
theorem Valid.find_after_compress (H : Valid t f) {x i : V} (p : OnPath t x i) :
    (find (compress t x).value.1 i).Ensures 2 (fun y => y = f i) := by
  let u := (compress t x).value.1
  obtain ⟨_, (ok : Valid u f), _, path, _⟩ := (H.compress_spec x).2
  have direct : u.parent i = f i := path i p
  have next : u.parent (f i) = f i := (ok.root _).mpr (H.fixed _)
  refine ⟨?_, ok.find_eq i⟩
  change (find u i).cost ≤ 2
  unfold find
  rw [Nat.add_comm 1, follow]
  by_cases e : f i = i
  · simp [Measured.bind, Measured.pure, direct, e]
  cases Nat.log 2 (Fintype.card V) with
  | zero => simp [Measured.bind, Measured.pure, direct, e, follow]
  | succ k => simp [Measured.bind, Measured.pure, direct, next, e, follow]

end Compression
end AlgorithmAnalysis.Disjoint
