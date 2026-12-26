module
public import AlgorithmAnalysis.Profile.Prices.Digits
public import AlgorithmAnalysis.Profile.Prices.Compile
public import AlgorithmAnalysis.Core.Tabulate

/-!
# Compiling chains into blocks of marginal prices

For each step of a chain the compiler records one rate per coordinate.
Each evaluation multiplies the marginal by the number of units bought
inside that step. The event counters charge a table entry per coordinate
during construction and a visit per coordinate during evaluation.
-/

@[expose] public section
namespace AlgorithmAnalysis.Profile
open Finset
namespace Blocks
abbrev V (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

structure Block (d : ℕ) where
  start : V d
  target : V d
  rate : V d

inductive Entry | write | read

def build (p : V d) : List (V d) → Measured Entry (V d × List (Block d))
  | [] => .pure (0, [])
  | t :: l => (build t l).bind fun (a, blocks) =>
      let z := total a
      (Measured.tabulate fun i =>
        let r := z - a i + 1
        (⟨(a i + (t i - p i) * r, r), 1⟩ : Measured Entry (ℕ × ℕ))).map fun v =>
          (fun i => (v i).1, ⟨p, t, fun i => (v i).2⟩ :: blocks)

def eval (x : V d) : List (Block d) → Measured Entry ℕ
  | [] => .pure 0
  | b :: l => (Measured.count Entry (fun z i =>
       z + (min (x i) (b.target i) - b.start i) * b.rate i) 0 (List.finRange d)).bind
       fun u => (eval x l).map (u + ·)

variable {p b t : V d} {l : List (V d)}

theorem build_cons (p t : V d) (l : List (V d)) :
    let z := build t l
    let a := z.value.1
    let r := fun i => total a - a i + 1
    build p (t :: l) =
      ⟨(fun i => a i + (t i - p i) * r i, ⟨p, t, r⟩ :: z.value.2), z.cost + d⟩ := by
  simp [build, Measured.bind, Measured.map]

theorem eval_cons (x p t r : V d) (blocks : List (Block d)) :
    eval x (⟨p, t, r⟩ :: blocks) =
      ⟨(∑ i, (min (x i) (t i) - p i) * r i) + (eval x blocks).value,
        d + (eval x blocks).cost⟩ := by
  have fold (f : Fin d → ℕ) :
      (List.finRange d).foldl (fun z i => z + f i) 0 = ∑ i, f i := by
    have eq := List.sum_toFinset f (List.nodup_finRange d)
    rw [List.toFinset_finRange, List.sum_eq_foldl, List.foldl_map] at eq
    exact eq.symm
  rw [eval, Measured.count_exact]
  simp only [Measured.bind, Measured.map, List.length_finRange,
    fold (fun i => (min (x i) (t i) - p i) * r i)]

theorem eval_cost (x : V d) (blocks : List (Block d)) :
    (eval x blocks).cost = d * blocks.length := by
  induction blocks with
  | nil => simp [eval, Measured.pure]
  | cons block blocks ih =>
    obtain ⟨a, b, r⟩ := block
    rw [eval_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    simp [ih, Nat.add_comm]

/-- Subtracting the cached reward on one axis leaves the room on all
other axes. The extra unit makes the required comparison strict. -/
theorem rate_eq (a : V d) (w : Rates (Fin d)) (cached : ∀ i, a i = axisRoom b t w i)
    (i : Fin d) : total a - a i + 1 = room b t w i + 1 := by
  rw [total, ← sum_erase_add _ _ (mem_univ i), Nat.add_sub_cancel]
  exact congrArg (· + 1) (sum_congr rfl (fun j _ => cached j))

theorem axis_step (pt : p ≤ t) (tb : t ≤ b) (fit : ∀ u ∈ l, u ≤ b)
    (lo : ∀ u ∈ l, t ≤ u) (i : Fin d) :
    axisRoom b p (rates b (t :: l)) i =
      axisRoom b t (rates b l) i + (t i - p i) * (room b t (rates b l) i + 1) := by
  have a : p i ≤ t i := pt i
  have c : t i ≤ b i := tb i
  have split : b i - p i = (t i - p i) + (b i - t i) := by omega
  rw [axisRoom, split, sum_range_add, rates, Nat.add_comm]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [← Nat.add_assoc, Nat.add_sub_of_le a, impose, ite_eq_right (by omega)]
  · have fixed (r) (hr : r ∈ range (t i - p i)) :
        impose b t (rates b l) i (p i + r) = room b t (rates b l) i + 1 := by
      have lt := mem_range.mp hr
      exact impose_exact fit lo i _ (by omega)
    rw [sum_congr rfl fixed]
    simp

theorem fee_prefix (fit : ∀ u ∈ l, u ≤ b) (lo : ∀ u ∈ l, t ≤ u)
    {x : V d} (xt : x ≤ t) :
    fee (rates b (t :: l)) x = ∑ i, x i * (room b t (rates b l) i + 1) := by
  rw [rates, fee]
  refine sum_congr rfl fun i _ => ?_
  have rate (r) (hr : r ∈ range (x i)) :
      impose b t (rates b l) i r = room b t (rates b l) i + 1 :=
    impose_exact fit lo i _ ((mem_range.mp hr).trans_le (xt i))
  rw [sum_congr rfl rate]
  simp

/-- Clip the argument separately at each endpoint of a block. Only
the interval between the clipped points contributes to this block. -/
theorem fee_step (pt : p ≤ t) (fit : ∀ u ∈ l, u ≤ b) (lo : ∀ u ∈ l, t ≤ u)
    (x : V d) :
    (∑ i, (min (x i) (t i) - p i) * (room b t (rates b l) i + 1)) +
      fee (rates b (t :: l)) (x ⊓ p) = fee (rates b (t :: l)) (x ⊓ t) := by
  rw [fee_prefix fit lo (inf_le_right.trans pt), fee_prefix fit lo inf_le_right,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.add_mul]
  have le : p i ≤ t i := pt i
  have eq : min (x i) (t i) - p i + (x ⊓ p) i = (x ⊓ t) i := by
    change min (x i) (t i) - p i + min (x i) (p i) = min (x i) (t i)
    omega
  rw [eq]

theorem build_size (p : V d) (l : List (V d)) :
    (build p l).cost = d * l.length ∧ (build p l).value.2.length = l.length := by
  induction l generalizing p with
  | nil => simp [build, Measured.pure]
  | cons t l ih => simp [build_cons, (ih t).1, (ih t).2, Nat.mul_succ]

theorem build_spec {b p : V d} {l : List (V d)}
    (chain : l.Pairwise (· ≤ ·)) (fit : ∀ t ∈ l, t ≤ b) (lo : ∀ t ∈ l, p ≤ t) (pb : p ≤ b) :
    let z := build p l
    z.cost = d * l.length ∧ z.value.2.length = l.length ∧
      (∀ i, z.value.1 i = axisRoom b p (rates b l) i) ∧
      (∀ x, (eval x z.value.2).cost = d * l.length ∧
       (eval x z.value.2).value + fee (rates b l) (x ⊓ p) = fee (rates b l) x) := by
  induction l generalizing p with
  | nil => simp [build, Measured.pure, rates, axisRoom, eval, fee]
  | cons t l ih =>
    obtain ⟨order, tail⟩ := List.pairwise_cons.mp chain
    have pt := lo t List.mem_cons_self
    have tb := fit t List.mem_cons_self
    have hb : ∀ u ∈ l, u ≤ b := fun u hu => fit u (List.mem_cons_of_mem _ hu)
    obtain ⟨cost, length, cached, evaluated⟩ := ih tail hb order tb
    have rate := rate_eq _ _ cached
    simp only [build_cons, cost, length, List.length_cons, Nat.mul_succ d l.length, rate]
    refine ⟨trivial, trivial, fun i => ?_, ?_⟩
    · rw [cached, axis_step pt tb hb order]
    intro x
    rw [eval_cons]
    obtain ⟨count, value⟩ := evaluated x
    refine ⟨by simp [count, Nat.add_comm], ?_⟩
    have above := fee_above (rates b l) b t x
    have block := fee_step pt hb order x
    rw [rates] at block ⊢
    dsimp only
    omega

theorem eval_spec {b : V d} {l : List (V d)} (chain : l.Pairwise (· ≤ ·))
    (fit : ∀ t ∈ l, t ≤ b) (x : V d) :
    eval x (build 0 l).value.2 = ⟨fee (rates b l) x, d * l.length⟩ := by
  have low : ∀ t ∈ l, (0 : V d) ≤ t := fun _ _ _ => Nat.zero_le _
  obtain ⟨cost, value⟩ := (build_spec chain fit low (fun _ => Nat.zero_le _)).2.2.2 x
  have zero : x ⊓ 0 = 0 := inf_eq_right.mpr (fun _ => Nat.zero_le _)
  rw [zero, show fee (rates b l) 0 = 0 from by simp [fee], Nat.add_zero] at value
  exact congrArg₂ Measured.mk value cost

section Schedules

variable {axes : List (Fin d)} {y : V d}

/-- Store the blocks of the chain indexed by y. The array of remaining
rewards is needed only during construction. -/
def compile (b : V d) (axes : List (Fin d)) (y : V d) :=
  (build 0 (schedule b axes y)).map Prod.snd

def response (blocks : List (Block d)) (x : V d) := (eval x blocks).value

theorem compile_cost (b : V d) (axes : List (Fin d)) (y : V d) :
    (compile b axes y).cost = d * (schedule b axes y).length :=
  (build_size _ _).1

theorem response_cost (b : V d) (axes : List (Fin d)) (y x : V d) :
    (eval x (compile b axes y).value).cost = d * (schedule b axes y).length := by
  rw [eval_cost]
  exact congrArg (d * ·) (build_size _ _).2

theorem response_eq (cover : ∀ i, b i ≠ 0 → i ∈ axes) (hy : y ≤ b) :
    response (compile b axes y).value = probe b axes y := by
  obtain ⟨chain, mem⟩ := schedule_spec axes cover hy
  funext x
  exact congrArg Measured.value (eval_spec chain (fun _ hx => ((mem _).mp hx).1) x)

/-- Compile each requested chain before scoring the competing profiles. -/
def test (b : V d) (axes : List (Fin d)) (A B : Finset (V d)) :=
  decide (∀ y ∈ middle b,
    let blocks := (compile b axes y).value
    score (response blocks) A ≤ score (response blocks) B)

theorem test_eq (cover : ∀ i, b i ≠ 0 → i ∈ axes) (A B : Finset (V d)) :
    test b axes A B = Profile.test b axes A B := by
  apply Bool.eq_iff_iff.mpr
  simp only [test, Profile.test, decide_eq_true_eq]
  constructor
  · intro ok y hy
    rw [← response_eq cover (mem_box.mp (mem_filter.mp hy).1)]
    exact ok y hy
  intro ok y hy
  rw [response_eq cover (mem_box.mp (mem_filter.mp hy).1)]
  exact ok y hy

theorem test_spec (cover : ∀ i, b i ≠ 0 → i ∈ axes)
    (A B : Finset (V d)) (sub : A ⊆ box b) :
    test b axes A B = true ↔ Covered A B := by
  rw [test_eq cover, Profile.test_spec axes cover A B sub]

/-- The chains indexed by the middle rank partition the entire box. -/
theorem schedule_sum (cover : ∀ i, b i ≠ 0 → i ∈ axes) :
    ∑ y ∈ middle b, (schedule b axes y).length = (box b).card := by
  let part (y : V d) := (schedule b axes y).toFinset
  have mem (x y : V d) : x ∈ part y ↔ x ∈ schedule b axes y := List.mem_toFinset
  have inside {x y} (hy : y ∈ middle b) (hx : x ∈ part y) : x ≤ b := by
    have top := mem_box.mp (mem_filter.mp hy).1
    exact (((schedule_spec axes cover top).2 x).mp ((mem x y).mp hx)).1
  have union : (middle b).biUnion part = box b := by
    ext x
    rw [mem_biUnion, mem_box]
    constructor
    · rintro ⟨y, hy, hx⟩
      exact inside hy hx
    intro hx
    obtain ⟨y, ⟨hy, member⟩, _⟩ := schedule_partition axes cover hx
    exact ⟨y, hy, (mem x y).mpr member⟩
  have disjoint : Set.PairwiseDisjoint ↑(middle b) part := by
    intro y hy z hz ne
    apply Finset.disjoint_left.mpr
    intro x xy xz
    exact ne ((schedule_partition axes cover (inside hy xy)).unique
      ⟨hy, (mem x y).mp xy⟩ ⟨hz, (mem x z).mp xz⟩)
  rw [← union, card_biUnion disjoint]
  apply sum_congr rfl
  intro y hy
  have top := mem_box.mp (mem_filter.mp hy).1
  exact (List.toFinset_card_of_nodup (schedule_strict axes cover top).nodup).symm

/-- Aggregate entry counts for the entire family. Each point in the box
contributes one block in exactly one schedule. -/
theorem all_entries (cover : ∀ i, b i ≠ 0 → i ∈ axes) (x : V d) :
    (∑ y ∈ middle b, (compile b axes y).cost) = d * (box b).card ∧
    (∑ y ∈ middle b, (eval x (compile b axes y).value).cost) = d * (box b).card := by
  simp only [compile_cost, response_cost, ← mul_sum, schedule_sum cover, and_self]

end Schedules
end Blocks
end AlgorithmAnalysis.Profile
