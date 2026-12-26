module
public import AlgorithmAnalysis.Core.Cost
public import AlgorithmAnalysis.Graphs.Traversal.Bucket

/-!
# Monotone label setting with a goal test

A route starts at any vertex with a finite seed. Each arc extends the label
monotonically and cannot lower it. A minimum pending label is therefore
final before its outgoing row is scanned. The event count charges one
comparison per candidate after the first, and one relaxation per arc visited.
-/

@[expose] public section
namespace AlgorithmAnalysis.Setting
variable {n : ℕ} {L : Type} [LinearOrder L]

structure System (n : ℕ) (L : Type) where
  row : Bucket.Row n
  seed : Fin n → WithTop L
  extend : Fin n → Fin n → L → L

def Safe (G : System n L) :=
  ∀ x, ∀ y ∈ G.row x, Monotone (G.extend x y) ∧ ∀ b, b ≤ G.extend x y b

inductive Route (G : System n L) : Fin n → L → Prop
  | start {x} {b : L} (h : G.seed x = b) : Route G x b
  | step {x y b} (p : Route G x b) (e : y ∈ G.row x) : Route G y (G.extend x y b)

def ExactAt (G : System n L) (r : Fin n → WithTop L) (x : Fin n) :=
  (∀ b : L, r x = b → Route G x b) ∧ (∀ b : L, Route G x b → r x ≤ b)

inductive Event | compare | relax

def pick (d : Fin n → WithTop L) (x : Fin n) (xs : List (Fin n)) :=
  xs.foldl (fun i j => if d j < d i then j else i) x

def relax (G : System n L) (x : Fin n) (d : Fin n → WithTop L) (y : Fin n) :=
  let offer := (d x).map (G.extend x y)
  Function.update d y (min (d y) offer)

def run (G : System n L) (stop : Fin n → Bool) :
    ℕ → List (Fin n) → (Fin n → WithTop L) → Measured Event (Fin n → WithTop L)
  | 0, _, d => Measured.pure d
  | _+1, [], d => Measured.pure d
  | k+1, i::l, d =>
    (Measured.count Event (fun x y => if d y < d x then y else x) i l).bind fun x =>
      if stop x then Measured.pure d
      else (Measured.count Event (relax G x) d (G.row x)).bind fun d' =>
        run G stop k ((i::l).erase x) d'

def work (G : System n L) :=
  n * (n - 1) / 2 + ((List.finRange n).map fun x => (G.row x).length).sum

def search (G : System n L) (stop : Fin n → Bool) :=
  run G stop n (List.finRange n) G.seed

section Invariant

variable {G : System n L} {d : Fin n → WithTop L} {q : List (Fin n)} {x y : Fin n}

/-- The chosen vertex is present and minimizes the tentative label. -/
theorem pick_spec (d : Fin n → WithTop L) (i : Fin n) (l : List (Fin n)) :
    pick d i l ∈ i :: l ∧ ∀ y ∈ i :: l, d (pick d i l) ≤ d y := by
  induction l generalizing i with
  | nil => simp [pick]
  | cons j l ih =>
    unfold pick
    rw [List.foldl_cons]
    split
    next lt =>
      obtain ⟨mem, least⟩ := ih j
      refine ⟨List.mem_cons_of_mem i mem, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact (least _ List.mem_cons_self).trans lt.le
      exact least _ h
    next ge =>
      obtain ⟨mem, least⟩ := ih i
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp mem with e | h
        · exact List.mem_cons.mpr (.inl e)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact least _ (List.mem_cons.mpr (.inl h))
      rcases List.mem_cons.mp h with rfl | h
      · exact (least _ List.mem_cons_self).trans (le_of_not_gt ge)
      exact least _ (List.mem_cons_of_mem _ h)

def Realized (G : System n L) (d : Fin n → WithTop L) :=
  ∀ x (b : L), d x = b → Route G x b

/-- All routes to a settled vertex are bounded by its label from below.
The same bound holds after extending any such route by one more arc. -/
structure Invariant (G : System n L) (q : List (Fin n)) (d : Fin n → WithTop L) : Prop where
  attained : Realized G d
  seed : ∀ x, d x ≤ G.seed x
  final : ∀ x ∉ q, ∀ b, Route G x b → d x ≤ b
  closed : ∀ x ∉ q, ∀ y ∈ G.row x, ∀ b, Route G x b → d y ≤ G.extend x y b

theorem Invariant.start (G : System n L) : Invariant G (List.finRange n) G.seed :=
  ⟨fun _ _ h => .start h, fun _ => le_rfl, by simp, by simp⟩

/-- Follow a route to its first unsettled vertex. Any extension can only
increase the label carried there. -/
theorem Invariant.minimum (H : Invariant G q d) (h : Safe G)
    (best : ∀ y ∈ q, d x ≤ d y) : ExactAt G d x := by
  have cut {y b} (p : Route G y b) : d y ≤ b ∨ d x ≤ b := by
    induction p with
    | start eq => exact .inl ((H.seed _).trans_eq eq)
    | @step u v b path edge ih =>
      have grow : (b : WithTop L) ≤ G.extend u v b :=
        WithTop.coe_le_coe.mpr ((h u v edge).2 b)
      by_cases hu : u ∈ q
      · exact .inr ((ih.elim (fun l => (best _ hu).trans l) id).trans grow)
      exact .inl (H.closed u hu v edge b path)
  exact ⟨H.attained x, fun _ p => (cut p).elim id id⟩

theorem Realized.relax_one (H : Realized G d) (e : y ∈ G.row x) :
    Realized G (relax G x d y) := by
  intro i b eq
  by_cases hi : i = y
  · subst i
    rw [relax, Function.update_self] at eq
    rcases le_total (d y) ((d x).map (G.extend x y)) with l | l
    · rw [min_eq_left l] at eq
      exact H y b eq
    rw [min_eq_right l] at eq
    cases a : d x using WithTop.recTopCoe with
    | top => simp [a] at eq
    | coe z =>
      rw [a, WithTop.map_coe, WithTop.coe_eq_coe] at eq
      exact eq ▸ (H x z a).step e
  rw [relax, Function.update_of_ne hi] at eq
  exact H i b eq

theorem relax_le (G : System n L) (x y : Fin n) (d : Fin n → WithTop L) :
    ∀ i, relax G x d y i ≤ d i := by
  intro i
  by_cases hi : i = y
  · subst i; simp [relax]
  simp [relax, hi]

theorem scan_row (H : Realized G d) (h : Safe G) (x : Fin n) (l : List (Fin n))
    (valid : ∀ y ∈ l, y ∈ G.row x) :
    let r := l.foldl (relax G x) d
    Realized G r ∧ (∀ y, r y ≤ d y) ∧
      ∀ y ∈ l, ∀ b : L, d x ≤ b → r y ≤ G.extend x y b := by
  induction l generalizing d with
  | nil => exact ⟨H, fun _ => le_rfl, by simp⟩
  | cons y l ih =>
    have e := valid y List.mem_cons_self
    have decrease := relax_le G x y d
    obtain ⟨attained, lower, sent⟩ :=
      ih (H.relax_one e) (fun _ hy => valid _ (List.mem_cons_of_mem _ hy))
    refine ⟨attained, fun i => (lower i).trans (decrease i), ?_⟩
    intro z hz b bound
    rcases List.mem_cons.mp hz with rfl | hz
    · apply (lower _).trans
      obtain ⟨a, eq, le⟩ := WithTop.le_coe_iff.mp bound
      rw [relax, Function.update_self, eq, WithTop.map_coe]
      exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr ((h _ _ e).1 le))
    exact sent z hz b ((decrease x).trans bound)

theorem Invariant.advance (H : Invariant G q d) (h : Safe G)
    (best : ∀ y ∈ q, d x ≤ d y) :
    Invariant G (q.erase x) ((G.row x).foldl (relax G x) d) := by
  obtain ⟨attained, lower, sent⟩ := scan_row H.attained h x (G.row x) (fun _ e => e)
  have bestRoute := (H.minimum h best).2
  refine ⟨attained, fun i => (lower i).trans (H.seed i), ?_, ?_⟩
  · intro i hi b p
    apply (lower i).trans
    by_cases ix : i = x
    · subst i; exact bestRoute b p
    exact H.final i (fun t => hi ((List.mem_erase_of_ne ix).mpr t)) b p
  · intro i hi j e b p
    by_cases ix : i = x
    · subst i; exact sent j e b (bestRoute b p)
    exact (lower j).trans (H.closed i (fun t => hi ((List.mem_erase_of_ne ix).mpr t)) j e b p)

end Invariant

def remaining (G : System n L) (l : List (Fin n)) :=
  l.length * (l.length - 1) / 2 + (l.map fun x => (G.row x).length).sum

omit [LinearOrder L] in
/-- Removing a selected vertex accounts for all comparisons on this
iteration and the full outgoing row. -/
theorem erase_work (G : System n L) {i x : Fin n} {l : List (Fin n)} (hx : x ∈ i :: l) :
    remaining G (i :: l) =
      l.length + (G.row x).length + remaining G ((i :: l).erase x) := by
  have charge := ((List.perm_cons_erase hx).map (fun y => (G.row y).length)).sum_eq
  unfold remaining
  rw [charge, List.map_cons, List.sum_cons, List.length_erase_of_mem hx,
    List.length_cons, Nat.add_sub_cancel]
  have square : l.length * (l.length - 1) + l.length = l.length * l.length := by
    cases l.length with
    | zero => rfl
    | succ k => simp [Nat.mul_succ]
  rw [Nat.succ_mul]
  omega

/-- A complete run pays for every pending row. A stopped run saves at
least the outgoing row of the selected goal. -/
theorem run_spec (G : System n L) (h : Safe G) (stop : Fin n → Bool)
    {k : ℕ} {q : List (Fin n)} {d : Fin n → WithTop L}
    (enough : q.length ≤ k) (H : Invariant G q d) :
    let z := run G stop k q d
    (z.cost = remaining G q ∧ (∀ x ∈ q, stop x = false) ∧ ∀ t, ExactAt G z.value t) ∨
      ∃ x ∈ q, stop x = true ∧ z.cost + (G.row x).length ≤ remaining G q ∧
        ExactAt G z.value x := by
  induction k generalizing q d with
  | zero =>
    have eq : q = [] := List.length_eq_zero_iff.mp (by omega)
    subst q
    exact .inl ⟨by simp [run, Measured.pure, remaining], by simp,
      fun t => ⟨H.attained t, H.final t (by simp)⟩⟩
  | succ k ih =>
    cases q with
    | nil =>
      exact .inl ⟨by simp [run, Measured.pure, remaining], by simp,
        fun t => ⟨H.attained t, H.final t (by simp)⟩⟩
    | cons i l =>
      let x := pick d i l
      have mem : x ∈ i :: l := (pick_spec d i l).1
      have best : ∀ y ∈ i :: l, d x ≤ d y := (pick_spec d i l).2
      have budget := erase_work G mem
      have time : ((i :: l).erase x).length ≤ k := by
        rw [List.length_erase_of_mem mem]; omega
      rw [run, Measured.count_exact]
      rw [show l.foldl (fun i j => if d j < d i then j else i) i = x from rfl]
      by_cases halted : stop x = true
      · simp only [Measured.bind, halted, ↓reduceIte, Measured.pure]
        exact .inr ⟨x, mem, halted, by omega, H.minimum h best⟩
      simp only [Measured.bind, halted, Bool.false_eq_true, ↓reduceIte, Measured.count_exact]
      rcases ih time (H.advance h best) with ⟨cost, all, result⟩ | ⟨v, hv, goal, cost, result⟩
      · refine .inl ⟨?_, ?_, result⟩
        · rw [cost]; omega
        intro y hy
        by_cases e : y = x
        · subst y; simpa using halted
        exact all y ((List.mem_erase_of_ne e).mpr hy)
      refine .inr ⟨v, List.mem_of_mem_erase hv, goal, ?_, result⟩
      omega

omit [LinearOrder L] in
theorem initial_work (G : System n L) : remaining G (List.finRange n) = work G := by
  simp [remaining, work]

theorem goal_spec (G : System n L) (h : Safe G) (t : Fin n) :
    let z := search G (fun x => x == t)
    z.cost + (G.row t).length ≤ work G ∧ ExactAt G z.value t := by
  rcases run_spec G h (fun x => x == t) (k := n) (by simp) (Invariant.start G) with
    ⟨_, all, _⟩ | ⟨v, _, eq, cost, result⟩
  · have := all t (List.mem_finRange t)
    simp at this
  obtain rfl := beq_iff_eq.mp eq
  rw [initial_work] at cost
  exact ⟨cost, result⟩

theorem search_spec (G : System n L) (h : Safe G) (t : Fin n) :
    (search G (fun x => x == t)).Ensures (work G) (fun d => ExactAt G d t) := by
  obtain ⟨cost, result⟩ := goal_spec G h t
  exact ⟨(Nat.le_add_right _ _).trans cost, result⟩

theorem all_spec (G : System n L) (h : Safe G) :
    let z := search G (fun _ => false)
    z.cost = work G ∧ ∀ t, ExactAt G z.value t := by
  rcases run_spec G h (fun _ => false) (k := n) (by simp) (Invariant.start G) with
    ⟨cost, _, result⟩ | ⟨_, _, eq, _⟩
  · exact ⟨cost.trans (initial_work G), result⟩
  contradiction

theorem ExactAt.le_iff {G : System n L} {d : Fin n → WithTop L} {x : Fin n}
    (H : ExactAt G d x) (z : L) :
    d x ≤ z ↔ ∃ b ≤ z, Route G x b := by
  constructor
  · intro l
    obtain ⟨b, eq, h⟩ := WithTop.le_coe_iff.mp l
    exact ⟨b, h, H.1 _ eq⟩
  · rintro ⟨b, h, path⟩
    exact (H.2 _ path).trans (WithTop.coe_le_coe.mpr h)

theorem ExactAt.unique {G : System n L} {d r : Fin n → WithTop L} {x : Fin n}
    (H : ExactAt G d x) (R : ExactAt G r x) : d x = r x := by
  have bound {f g : Fin n → WithTop L} (u : ExactAt G f x) (v : ExactAt G g x) :
      f x ≤ g x := by
    cases eq : g x using WithTop.recTopCoe with
    | top => exact le_top
    | coe b => exact u.2 _ (v.1 _ eq)
  exact le_antisymm (bound H R) (bound R H)

/-- Stopping at the requested goal gives the same label as completing
the scan, even when the goal is unreachable. -/
theorem goal_eq_all (G : System n L) (h : Safe G) (t : Fin n) :
    (search G (fun x => x == t)).value t = (search G (fun _ => false)).value t :=
  (goal_spec G h t).2.unique ((all_spec G h).2 t)

end AlgorithmAnalysis.Setting
