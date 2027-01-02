module
public import AlgorithmAnalysis.Advanced.SweepEvents
public import Mathlib.Data.Set.Card

/-!
# Rectangle union by vertical strips

Half-open integer rectangles partition into unit cells. Between
successive event abscissae the number of covered rows is constant.
The area contributed by that strip is its width times this count.
Events at the same abscissa contribute no intervening area.
-/

@[expose] public section
namespace AlgorithmAnalysis.RectangleUnion
open SlabSweep

structure Box where
  x₁ : ℤ
  y₁ : ℤ
  x₂ : ℤ
  y₂ : ℤ
  deriving Repr

namespace Box
def left (b : Box) := min b.x₁ b.x₂
def right (b : Box) := max b.x₁ b.x₂
def bottom (b : Box) := min b.y₁ b.y₂
def top (b : Box) := max b.y₁ b.y₂
def contains (b : Box) (x y : ℤ) : Prop :=
  b.left ≤ x ∧ x < b.right ∧ b.bottom ≤ y ∧ y < b.top

instance (b : Box) (x y : ℤ) : Decidable (b.contains x y) := by unfold contains; infer_instance

def enter (b : Box) : Event := ⟨b.left,b.bottom,b.top,1⟩
def leave (b : Box) : Event := ⟨b.right,b.bottom,b.top,-1⟩

end Box

def cells (bs : List Box) : Set (ℤ × ℤ) := {p | ∃ b ∈ bs, b.contains p.1 p.2}

def events (bs : List Box) := bs.flatMap fun b => [b.enter,b.leave]

def depth (es : List Event) (x y : ℤ) :=
  -(es.map fun e => if x < e.x then e.gain y else 0).sum

variable {a : Axis} {e : Event} {es qs : List Event} {x y : ℤ} {t : Tree} {bs : List Box}

theorem events_length (bs : List Box) : (events bs).length = 2*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (b.enter::b.leave::events bs).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem events_balanced (bs : List Box) : Balanced (events bs) := by
  intro y
  induction bs with
  | nil => simp [future,events]
  | cons b bs ih =>
    change future (b.enter::b.leave::events bs) y = 0
    rw [future_cons,future_cons,ih]
    simp only [Box.enter,Box.leave,Event.gain]
    by_cases h : b.bottom ≤ y ∧ y < b.top <;> simp [h]

theorem depth_perm (perm : qs.Perm es) (x y : ℤ) : depth qs x y = depth es x y :=
  congrArg Neg.neg (perm.map fun e => if x < e.x then e.gain y else 0).sum_eq

theorem depth_cons (e : Event) (es : List Event) (x y : ℤ) :
    depth (e::es) x y = depth es x y - (if x < e.x then e.gain y else 0) := by
  simp [depth,sub_eq_add_neg]

theorem depth_add (b : Box) (bs : List Box) (x y : ℤ) :
    depth (events (b::bs)) x y = depth (events bs) x y + if b.contains x y then 1 else 0 := by
  change depth (b.enter::b.leave::events bs) x y = _
  rw [depth_cons,depth_cons]
  have lr : b.left ≤ b.right := min_le_max
  simp only [Box.enter,Box.leave,Event.gain,Box.contains]
  split_ifs <;> omega

theorem depth_spec (bs : List Box) (x y : ℤ) :
    0 ≤ depth (events bs) x y ∧ (0 < depth (events bs) x y ↔ (x,y) ∈ cells bs) := by
  induction bs with
  | nil => simp [depth,events,cells]
  | cons b bs ih =>
    rw [depth_add]
    have eq : (x,y) ∈ cells (b::bs) ↔ b.contains x y ∨ (x,y) ∈ cells bs := by simp [cells]
    rw [eq,← ih.2]
    by_cases h : b.contains x y <;> simp [h] <;> omega

theorem depth_before (early : ∀ q ∈ es, x < q.x) (y : ℤ) :
    depth es x y = future es y := by
  unfold depth future
  rw [List.map_congr_left (g := fun e => e.gain y)
    (fun e m => ite_eq_left (early e m))]

theorem depth_strip (sorted : (e::es).Pairwise (· ≤ ·)) (lt : x < e.x) (y : ℤ) :
    depth (e::es) x y = future (e::es) y := by
  apply depth_before
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact lt
  exact lt.trans_le (Event.ordered ((List.pairwise_cons.mp sorted).1 _ m))

theorem depth_after (le : e.x ≤ x) (es : List Event) (y : ℤ) :
    depth (e::es) x y = depth es x y := by
  rw [depth_cons,ite_eq_right le.not_gt,sub_zero]

def region (x : ℤ) (es : List Event) : Set (ℤ × ℤ) :=
  {p | x ≤ p.1 ∧ 0 < depth es p.1 p.2}

def rows (es : List Event) : Set ℤ := {y | 0 < future es y}

theorem rows_eq (mono : Monotone a.cut) (loc : Located a es) :
    rows es = ↑{y ∈ Finset.Ico a.left a.right | 0 < future es y} := by
  ext y
  simp only [rows,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter]
  refine ⟨fun pos => ⟨?_,pos⟩,And.right⟩
  by_contra miss
  exact pos.ne (loc.outside mono miss).symm

theorem decomposition (sorted : (e::es).Pairwise (· ≤ ·)) (le : x ≤ e.x) :
    region x (e::es) = Set.Ico x e.x ×ˢ rows (e::es) ∪ region e.x es := by
  ext ⟨u,v⟩
  simp only [region,rows,Set.mem_ofPred_eq,Set.mem_union,Set.mem_prod,Set.mem_Ico]
  rcases lt_or_ge u e.x with lt|ge
  · rw [depth_strip sorted lt]
    omega
  · rw [depth_after ge]
    omega

theorem disjoint (x : ℤ) (e : Event) (es : List Event) :
    Disjoint (Set.Ico x e.x ×ˢ rows (e::es)) (region e.x es) :=
  Set.disjoint_left.mpr fun _ first next => first.1.2.not_ge next.1

def width (a : Axis) (t : Tree) :=
  Summary.covered a.left a.right (Tree.read a a.height 0 t)

def strip : Contribution ℕ :=
  fun a x e t _ => (e.x-x).toNat * width a t

theorem width_spec (mono : Monotone a.cut) (loc : Located a es) (s : Status a es t)
    (nonneg : ∀ y, 0 ≤ future es y) : width a t = (rows es).ncard := by
  rw [rows_eq mono loc,Set.ncard_coe_finset]
  exact (s.summary mono).positive (mono (Nat.zero_le _)) (fun y _ => nonneg y)

theorem strip_spec (mono : Monotone a.cut) (loc : Located a (e::es))
    (sorted : (e::es).Pairwise (· ≤ ·)) (s : Status a (e::es) t) (le : x ≤ e.x)
    (nonneg : ∀ y, 0 ≤ depth (e::es) x y) (old : ℤ) :
    strip a x e t old = (Set.Ico x e.x ×ˢ rows (e::es)).ncard := by
  rw [strip,Set.ncard_prod,← Finset.coe_Ico,Set.ncard_coe_finset,Int.card_Ico]
  rcases le.eq_or_lt with rfl|lt
  · simp
  · rw [width_spec mono loc s (fun y => by rw [← depth_strip sorted lt]; exact nonneg y)]

theorem sweep_spec (mono : Monotone a.cut) (loc : Located a es) (sorted : es.Pairwise (· ≤ ·))
    (s : Status a es t) (early : ∀ e ∈ es, x ≤ e.x)
    (nonneg : ∀ u, x ≤ u → ∀ v, 0 ≤ depth es u v) :
    (region x es).Finite ∧ (sweep strip a x t es).value = (region x es).ncard := by
  induction es generalizing x t with
  | nil =>
    have empty : region x [] = ∅ := by ext; simp [region,depth]
    simp [empty,sweep,Measured.pure]
  | cons e es ih =>
    have le := early e List.mem_cons_self
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨valid,_⟩ := s.step mono loc
    have tail : ∀ u, e.x ≤ u → ∀ v, 0 ≤ depth es u v := by
      intro u hu v
      rw [← depth_after hu]
      exact nonneg u (le.trans hu) v
    obtain ⟨finite,count⟩ := ih loc.tail rest valid (fun q m => Event.ordered (first q m)) tail
    have fin : (Set.Ico x e.x ×ˢ rows (e::es)).Finite := by
      rw [rows_eq mono loc]
      exact (Set.finite_Ico _ _).prod (Finset.finite_toSet _)
    rw [decomposition sorted le]
    refine ⟨fin.union finite,?_⟩
    rw [Set.ncard_union_eq (disjoint _ _ _) fin finite]
    simp only [sweep,Measured.bind,Measured.map,count,strip_spec mono loc sorted s le
      (nonneg x le_rfl)]

theorem region_eq (perm : es.Perm (events bs)) (sorted : es.Pairwise (· ≤ ·)) :
    region (start es) es = cells bs := by
  ext ⟨u,v⟩
  simp only [region,Set.mem_ofPred_eq,depth_perm perm,(depth_spec bs u v).2]
  refine ⟨And.right,fun m => ⟨?_,m⟩⟩
  by_contra! lt
  have before := depth_before (es := es) (fun q mq => lt.trans_le (start_le sorted q mq)) v
  rw [future_perm perm,events_balanced bs v,depth_perm perm] at before
  exact ((depth_spec _ _ _).2.mpr m).ne before.symm

/-- Area of the union of the input rectangles, in unit squares. -/
def area (bs : List Box) := execute strip (events bs)

theorem area_spec (bs : List Box) :
    (cells bs).Finite ∧ (area bs).value = (cells bs).ncard := by
  have r := schedule_spec (events bs)
  have balanced : Balanced (schedule (events bs)).value.2 := by
    intro y
    rw [future_perm r.perm,events_balanced bs y]
  have result := sweep_spec r.mono r.located r.sorted (Status.initial _ balanced)
    (start_le r.sorted) (fun x _ y => by rw [depth_perm r.perm]; exact (depth_spec _ _ _).1)
  rw [region_eq r.perm r.sorted] at result
  exact result

theorem area_cost (bs : List Box) : (area bs).cost ≤ budget (2*bs.length) := by
  rw [← events_length]
  exact execute_cost _ _

end AlgorithmAnalysis.RectangleUnion
