module
public import AlgorithmAnalysis.Advanced.SweepEvents
public import Mathlib.Data.Set.Card

/-!
# Orthogonal intersections by a closed endpoint sweep

A horizontal segment enters at its left endpoint and leaves at its
right endpoint. At a common abscissa all vertical queries lie between
these actions. Each query therefore includes both endpoints, even for
a horizontal segment reduced to a single point.
-/

@[expose] public section
namespace AlgorithmAnalysis.Orthogonal
open SlabSweep Finset

structure Horizontal where
  x₁ : ℤ
  x₂ : ℤ
  y : ℤ
  deriving Repr

structure Vertical where
  x : ℤ
  y₁ : ℤ
  y₂ : ℤ
  deriving Repr

namespace Horizontal
def left (h : Horizontal) := min h.x₁ h.x₂
def right (h : Horizontal) := max h.x₁ h.x₂
def enter (h : Horizontal) : Event := ⟨h.left,h.y,h.y+1,1⟩
def leave (h : Horizontal) : Event := ⟨h.right,h.y,h.y+1,-1⟩
def points (h : Horizontal) := Set.Icc h.left h.right ×ˢ {h.y}
end Horizontal

namespace Vertical
def bottom (v : Vertical) := min v.y₁ v.y₂
def top (v : Vertical) := max v.y₁ v.y₂
def query (v : Vertical) : Event := ⟨v.x,v.bottom,v.top+1,0⟩
def points (v : Vertical) := ({v.x} : Set ℤ) ×ˢ Set.Icc v.bottom v.top
end Vertical

def hits (v : Vertical) (h : Horizontal) : Prop :=
  h.left ≤ v.x ∧ v.x ≤ h.right ∧ v.bottom ≤ h.y ∧ h.y ≤ v.top

instance (v : Vertical) (h : Horizontal) : Decidable (hits v h) := by unfold hits; infer_instance

def crossings (hs : List Horizontal) (vs : List Vertical) :=
  (vs ×ˢ hs).filter fun p => decide (hits p.1 p.2)

def endpoints (hs : List Horizontal) := hs.flatMap fun h => [h.enter,h.leave]

def events (hs : List Horizontal) (vs : List Vertical) := endpoints hs ++ vs.map Vertical.query

variable {e q : Event} {es qs : List Event} {a : Axis} {t : Tree}
  {hs : List Horizontal} {vs : List Vertical}

theorem events_length (hs : List Horizontal) (vs : List Vertical) :
    (events hs vs).length = 2*hs.length + vs.length := by
  induction hs with
  | nil => simp [events,endpoints]
  | cons h hs ih =>
    change (h.enter::h.leave::events hs vs).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem events_balanced (hs : List Horizontal) (vs : List Vertical) :
    Balanced (events hs vs) := by
  intro y
  induction hs with
  | nil =>
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change future (v.query::events [] vs) y = 0
      rw [future_cons,ih]
      have zero : v.query.gain y = 0 := by unfold Event.gain; split <;> rfl
      rw [zero,sub_zero]
  | cons h hs ih =>
    change future (h.enter::h.leave::events hs vs) y = 0
    rw [future_cons,future_cons,ih]
    by_cases b : h.y ≤ y ∧ y < h.y+1 <;> simp [Horizontal.enter,Horizontal.leave,Event.gain,b]

/-- Signed changes remaining after all queries at abscissa `x`, with sign reversed. -/
def active (es : List Event) (x y : ℤ) :=
  -(es.map fun e => if x < e.x ∨ x = e.x ∧ e.delta < 0 then e.gain y else 0).sum

theorem active_cons (e : Event) (es : List Event) (x y : ℤ) :
    active (e::es) x y = active es x y -
      if x < e.x ∨ x = e.x ∧ e.delta < 0 then e.gain y else 0 := by
  simp [active,sub_eq_add_neg]

theorem active_perm (perm : qs.Perm es) : active qs = active es := by
  funext x y
  exact congrArg Neg.neg (perm.map fun e =>
    if x < e.x ∨ x = e.x ∧ e.delta < 0 then e.gain y else 0).sum_eq

theorem at_head (sorted : (e::es).Pairwise (· ≤ ·)) (query : e.delta = 0) :
    active (e::es) e.x = future (e::es) := by
  funext y
  unfold active future
  congr 2
  apply List.map_congr_left
  intro q m
  have le : e ≤ q := (List.mem_cons.mp m).elim (fun eq => eq.ge)
    ((List.pairwise_cons.mp sorted).1 q)
  have := Event.before le
  by_cases zero : q.delta = 0
  · simp [Event.gain,zero]
  · exact ite_eq_left (by omega)

theorem after_head (le : e ≤ q) (query : q.delta = 0) (es : List Event) :
    active (e::es) q.x = active es q.x := by
  funext y
  have := Event.before le
  rw [active_cons,ite_eq_right (by omega),sub_zero]

def answer (es : List Event) (q : Event) :=
  if q.delta = 0 then ∑ y ∈ Ico q.lo q.hi, active es q.x y else 0

def objective (es : List Event) := (es.map (answer es)).sum

theorem objective_perm (perm : qs.Perm es) : objective qs = objective es := by
  have eq : answer qs = answer es := by unfold answer; rw [active_perm perm]
  rw [objective,eq]
  exact (perm.map _).sum_eq

theorem objective_cons (sorted : (e::es).Pairwise (· ≤ ·)) :
    objective (e::es) =
      (if e.delta = 0 then ∑ y ∈ Ico e.lo e.hi, future (e::es) y else 0) + objective es := by
  have tail : es.map (answer (e::es)) = es.map (answer es) := by
    apply List.map_congr_left
    intro q mq
    by_cases d : q.delta = 0
    · simp only [answer,after_head ((List.pairwise_cons.mp sorted).1 _ mq) d]
    · simp [answer,d]
  rw [objective,List.map_cons,List.sum_cons,tail]
  by_cases d : e.delta = 0
  · simp only [answer,d,at_head sorted d,objective]
  · simp [answer,d,objective]

def emit : Contribution ℤ := fun _ _ e _ total => if e.delta = 0 then total else 0

theorem sweep_spec (mono : Monotone a.cut) (loc : Located a es)
    (sorted : es.Pairwise (· ≤ ·)) (s : Status a es t) (x : ℤ) :
    (sweep emit a x t es).value = objective es := by
  induction es generalizing t x with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨valid,sum⟩ := s.step mono loc
    have tail := ih loc.tail (List.pairwise_cons.mp sorted).2 valid e.x
    rw [objective_cons sorted]
    simp only [sweep,Measured.bind,Measured.map,emit,sum,tail]

theorem active_empty (vs : List Vertical) (x y : ℤ) : active (events [] vs) x y = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change active (v.query::events [] vs) x y = 0
    rw [active_cons,ih]
    have zero : v.query.gain y = 0 := by unfold Event.gain; split <;> rfl
    rw [zero,ite_self,sub_zero]

theorem active_add (h : Horizontal) (hs : List Horizontal) (vs : List Vertical) (x y : ℤ) :
    active (events (h::hs) vs) x y =
      (if y = h.y then (if h.left ≤ x ∧ x ≤ h.right then 1 else 0) else 0) +
      active (events hs vs) x y := by
  change active (h.enter::h.leave::events hs vs) x y = _
  rw [active_cons,active_cons]
  have lr : h.left ≤ h.right := min_le_max
  simp only [Horizontal.enter,Horizontal.leave,Event.gain]
  split_ifs <;> omega

theorem query_result (v : Vertical) (hs : List Horizontal) (vs : List Vertical) :
    answer (events hs vs) v.query = ((hs.filter fun h => decide (hits v h)).length : ℤ) := by
  simp only [answer,Vertical.query,ite_true]
  induction hs with
  | nil => simp [active_empty]
  | cons h hs ih =>
    simp only [active_add,sum_add_distrib,ih,List.filter_cons,decide_eq_true_eq]
    simp only [sum_ite_eq',mem_Ico]
    by_cases hhit : hits v h
    · rw [ite_eq_left hhit,List.length_cons]
      unfold hits at hhit
      split_ifs <;> omega
    · rw [ite_eq_right hhit]
      unfold hits at hhit
      split_ifs <;> omega

theorem endpoint_total (es : List Event) (hs : List Horizontal) :
    ((endpoints hs).map (answer es)).sum = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change ((h.enter::h.leave::endpoints hs).map (answer es)).sum = 0
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    simp [answer,Horizontal.enter,Horizontal.leave]

theorem objective_spec (hs : List Horizontal) (vs : List Vertical) :
    objective (events hs vs) = (crossings hs vs).length := by
  rw [objective]
  conv_lhs => arg 1; arg 2; rw [events]
  rw [List.map_append,List.sum_append,endpoint_total,zero_add]
  suffices general : ∀ ws : List Vertical, ((ws.map Vertical.query).map
      (answer (events hs vs))).sum = (crossings hs ws).length from general vs
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,query_result]
    simp only [crossings,List.product_cons,List.filter_append,List.filter_map,
      List.length_append,List.length_map,Nat.cast_add,Function.comp_def]

/-- Intersecting pairs, counted with multiplicity. -/
def count (hs : List Horizontal) (vs : List Vertical) :=
  (execute emit (events hs vs)).map Int.toNat

theorem count_spec (hs : List Horizontal) (vs : List Vertical) :
    (count hs vs).value = (crossings hs vs).length := by
  have r := schedule_spec (events hs vs)
  have balanced : Balanced (schedule (events hs vs)).value.2 := by
    intro y
    rw [future_perm r.perm,events_balanced hs vs y]
  have result := sweep_spec r.mono r.located r.sorted (Status.initial _ balanced)
    (start (schedule (events hs vs)).value.2)
  rw [objective_perm r.perm,objective_spec] at result
  exact (congrArg Int.toNat result).trans (Int.toNat_natCast _)

theorem count_cost (hs : List Horizontal) (vs : List Vertical) :
    (count hs vs).cost ≤ budget (2*hs.length + vs.length) := by
  rw [← events_length]
  exact execute_cost _ _

def location (p : Vertical × Horizontal) := (p.1.x,p.2.y)

def intersections (hs : List Horizontal) (vs : List Vertical) :=
  (⋃ h ∈ hs, h.points) ∩ (⋃ v ∈ vs, v.points)

theorem mem_crossings {v : Vertical} {h : Horizontal} :
    (v,h) ∈ crossings hs vs ↔ v ∈ vs ∧ h ∈ hs ∧ hits v h := by
  simp [crossings,and_assoc]

theorem hits_iff (v : Vertical) (h : Horizontal) :
    hits v h ↔ location (v,h) ∈ h.points ∧ location (v,h) ∈ v.points := by
  simp [hits,location,Horizontal.points,Vertical.points,and_assoc]

theorem intersections_eq (hs : List Horizontal) (vs : List Vertical) :
    intersections hs vs = ↑((crossings hs vs).map location).toFinset := by
  ext p
  rw [intersections,Set.mem_inter_iff,Set.mem_iUnion₂,Set.mem_iUnion₂,
    Finset.mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨h,mh,hp⟩,v,mv,vp⟩
    have eq : location (v,h) = p := Prod.ext (show p.1 = v.x from vp.1).symm
      (show p.2 = h.y from hp.2).symm
    refine ⟨(v,h),mem_crossings.mpr ⟨mv,mh,(hits_iff _ _).mpr ?_⟩,eq⟩
    rw [eq]
    exact ⟨hp,vp⟩
  · rintro ⟨⟨v,h⟩,m,rfl⟩
    obtain ⟨mv,mh,hh⟩ := mem_crossings.mp m
    obtain ⟨hp,vp⟩ := (hits_iff _ _).mp hh
    exact ⟨⟨h,mh,hp⟩,v,mv,vp⟩

def Separate {α : Type} (points : α → Set (ℤ × ℤ)) (xs : List α) :=
  xs.Pairwise fun p q => Disjoint (points p) (points q)

theorem Separate.nodup {α : Type} {points : α → Set (ℤ × ℤ)} {xs : List α}
    (sep : Separate points xs) (inhabited : ∀ x, (points x).Nonempty) : xs.Nodup := by
  apply List.Pairwise.imp _ sep
  intro p q disj eq
  subst q
  obtain ⟨x,m⟩ := inhabited p
  exact Set.disjoint_left.mp disj m m

theorem Separate.unique {α : Type} {points : α → Set (ℤ × ℤ)} {xs : List α}
    {x y : α} {p : ℤ × ℤ} (sep : Separate points xs)
    (mx : x ∈ xs) (my : y ∈ xs) (hx : p ∈ points x) (hy : p ∈ points y) : x = y := by
  have : Std.Symm (fun a b => Disjoint (points a) (points b)) := ⟨fun _ _ h => h.symm⟩
  by_contra ne
  exact Set.disjoint_left.mp (List.Pairwise.forall sep mx my ne) hx hy

theorem locations_unique (hdisj : Separate Horizontal.points hs)
    (vdisj : Separate Vertical.points vs) : ((crossings hs vs).map location).Nodup := by
  have hn := hdisj.nodup (fun h => ⟨(h.left,h.y),⟨le_rfl,min_le_max⟩,rfl⟩)
  have vn := vdisj.nodup (fun v => ⟨(v.x,v.bottom),rfl,le_rfl,min_le_max⟩)
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ (vn.product hn))
  rintro ⟨v,h⟩ m ⟨w,k⟩ n eq
  obtain ⟨mv,mh,s⟩ := mem_crossings.mp m
  obtain ⟨mw,mk,t⟩ := mem_crossings.mp n
  obtain ⟨hp,vp⟩ := (hits_iff _ _).mp s
  obtain ⟨kp,wp⟩ := (hits_iff _ _).mp t
  rw [eq] at hp vp
  exact Prod.ext (vdisj.unique mv mw vp wp) (hdisj.unique mh mk hp kp)

/-- When parallel segments are disjoint each geometric intersection
belongs to just one pair. -/
theorem count_points (hdisj : Separate Horizontal.points hs)
    (vdisj : Separate Vertical.points vs) :
    (count hs vs).value = (intersections hs vs).ncard := by
  rw [count_spec,intersections_eq,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (locations_unique hdisj vdisj),List.length_map]

end AlgorithmAnalysis.Orthogonal
