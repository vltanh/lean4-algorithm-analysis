module
public import AlgorithmAnalysis.Advanced.SlabTree
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# Events of an orthogonal sweep

Sort by abscissa, giving positive increments precedence over queries
and queries precedence over negative increments. Each active depth is
the negative sum of the changes still to come when all intervals close.
-/

@[expose] public section
namespace AlgorithmAnalysis.SlabSweep
open Measured Finset

structure Event where
  x : ℤ
  lo : ℤ
  hi : ℤ
  delta : ℤ
  deriving Repr

def Event.key (e : Event) : Lex (ℤ × Lex (ℤ × Lex (ℤ × ℤ))) :=
  toLex (e.x,toLex (-e.delta,toLex (e.lo,e.hi)))

theorem Event.injective : Function.Injective Event.key := by
  rintro ⟨x,l,r,d⟩ ⟨x',l',r',d'⟩ eq
  simp [key] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

instance : LinearOrder Event := LinearOrder.lift' Event.key Event.injective

variable {a : Axis} {e q : Event} {es qs : List Event} {y : ℤ} {t : Tree}

theorem Event.before (h : e ≤ q) : e.x < q.x ∨ e.x = q.x ∧ q.delta ≤ e.delta := by
  change e.key ≤ q.key at h
  simp only [key,Prod.Lex.toLex_le_toLex] at h
  omega

theorem Event.ordered (h : e ≤ q) : e.x ≤ q.x := by
  have := before h
  omega

def Event.gain (e : Event) (y : ℤ) := if e.lo ≤ y ∧ y < e.hi then e.delta else 0

def future (es : List Event) (y : ℤ) := -(es.map fun e => e.gain y).sum

theorem future_cons (e : Event) (es : List Event) (y : ℤ) :
    future (e::es) y = future es y - e.gain y := by simp [future,sub_eq_add_neg]

theorem future_perm (perm : qs.Perm es) : future qs = future es := by
  funext y
  exact congrArg Neg.neg (perm.map (fun e => e.gain y)).sum_eq

def Balanced (es : List Event) := ∀ y, future es y = 0

def Located (a : Axis) (es : List Event) :=
  ∀ e ∈ es, a.has e.lo ∧ a.has e.hi

theorem Located.tail (h : Located a (e::es)) : Located a es :=
  fun q m => h q (List.mem_cons_of_mem _ m)

theorem Located.outside (h : Located a es) (mono : Monotone a.cut)
    (miss : y ∉ Ico a.left a.right) : future es y = 0 := by
  induction es with
  | nil => simp [future]
  | cons e es ih =>
    obtain ⟨lo,hi⟩ := h e List.mem_cons_self
    have l := (lo.bounds mono).1
    have r := (hi.bounds mono).2
    rw [mem_Ico] at miss
    rw [future_cons,ih h.tail,Event.gain,ite_eq_right (by omega),sub_zero]

def Status (a : Axis) (es : List Event) (t : Tree) :=
  Tree.Valid a a.height 0 t (future es)

theorem Status.initial (a : Axis) (h : Balanced es) : Status a es (.fill 0) :=
  .fill fun y _ => h y

theorem Status.summary (s : Status a es t) (mono : Monotone a.cut) :
    Summary.Valid a.left a.right (Tree.read a a.height 0 t) (future es) := by
  simpa only [Axis.stop,Nat.zero_add,Axis.left,Axis.right] using Tree.Valid.info s mono

inductive Work | compare | event | split

def advance (a : Axis) (e : Event) (t : Tree) :=
  ((Tree.run a e.lo e.hi e.delta a.height 0 t).reprice Work 1).bind (tick Work)

theorem Status.step (s : Status a (e::es) t) (mono : Monotone a.cut)
    (located : Located a (e::es)) :
    Status a es (advance a e t).value.1 ∧
    (advance a e t).value.2 = ∑ y ∈ Ico e.lo e.hi, future (e::es) y := by
  obtain ⟨lo,hi⟩ := located e List.mem_cons_self
  obtain ⟨valid,total⟩ := Tree.Valid.correct s mono lo hi e.delta
  constructor
  · refine valid.congr mono ?_
    intro y _
    rw [Tree.edit,future_cons,Event.gain]
    split <;> omega
  · refine total.trans ?_
    unfold Tree.selected
    rw [← sum_filter]
    have eq : {y ∈ a.span a.height 0 | e.lo ≤ y ∧ y < e.hi} = Ico e.lo e.hi := by
      ext y
      have l := (lo.bounds mono).1
      have r := (hi.bounds mono).2
      simp only [mem_filter,Axis.span,Axis.stop,Nat.zero_add,mem_Ico]
      unfold Axis.left at l
      unfold Axis.right at r
      omega
    rw [eq]

theorem advance_cost (mono : Monotone a.cut) (e : Event) (t : Tree) :
    (advance a e t).cost ≤ 2*a.height+1 := by
  simpa only [advance,Measured.bind,reprice,one_mul,tick_cost,Nat.add_le_add_iff_right]
    using Tree.run_cost mono a.height 0 t e.lo e.hi e.delta

def cuts (es : List Event) := es.flatMap fun e => [e.lo,e.hi]

theorem cuts_length (es : List Event) : (cuts es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [cuts,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

def schedule (es : List Event) :=
  ((compress (cuts es)).reprice Work 1).bind fun a =>
    ((Ordering.mergeSort es).reprice Work 1).map fun qs => (a,qs)

structure Ready (es : List Event) (a : Axis) (qs : List Event) : Prop where
  mono : Monotone a.cut
  located : Located a qs
  height : a.height = Nat.clog 2 (2*es.length)
  perm : qs.Perm es
  sorted : qs.Pairwise (· ≤ ·)

theorem schedule_spec (es : List Event) :
    Ready es (schedule es).value.1 (schedule es).value.2 := by
  obtain ⟨mono,mem,height,_⟩ := compress_spec (cuts es)
  obtain ⟨_,perm,sorted⟩ := Ordering.mergeSort_spec es
  rw [cuts_length] at height
  refine ⟨mono,?_,height,perm,sorted⟩
  intro e m
  exact ⟨mem _ (List.mem_flatMap.mpr ⟨e,perm.mem_iff.mp m,by simp⟩),
    mem _ (List.mem_flatMap.mpr ⟨e,perm.mem_iff.mp m,by simp⟩)⟩

theorem schedule_cost (es : List Event) :
    (schedule es).cost ≤ 2*es.length * Nat.clog 2 (2*es.length) +
      es.length * Nat.clog 2 es.length := by
  have h := (compress_spec (cuts es)).2.2.2
  rw [cuts_length] at h
  simp only [schedule,Measured.bind,reprice,Measured.map,one_mul]
  exact Nat.add_le_add h (Ordering.mergeSort_spec es).1

def start : List Event → ℤ
  | [] => 0
  | e::_ => e.x

theorem start_le (sorted : es.Pairwise (· ≤ ·)) : ∀ e ∈ es, start es ≤ e.x := by
  cases es with
  | nil => simp
  | cons q qs =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact Event.ordered ((List.pairwise_cons.mp sorted).1 _ m)

/-- The contribution of a strip or query can read the previous
abscissa, the tree before the update and the old sum on the event range. -/
abbrev Contribution (α : Type) := Axis → ℤ → Event → Tree → ℤ → α

variable {α : Type} [AddZeroClass α]

def sweep (emit : Contribution α) (a : Axis) :
    ℤ → Tree → List Event → Measured Work α
  | _,_,[] => .pure 0
  | x,t,e::es =>
    (advance a e t).bind fun z =>
      (sweep emit a e.x z.1 es).map fun rest => emit a x e t z.2 + rest

theorem sweep_cost (emit : Contribution α) (mono : Monotone a.cut)
    (x : ℤ) (t : Tree) (es : List Event) :
    (sweep emit a x t es).cost ≤ es.length * (2*a.height+1) := by
  induction es generalizing x t with
  | nil => simp [sweep,Measured.pure]
  | cons e es ih =>
    simp only [sweep,Measured.bind,Measured.map,List.length_cons,Nat.succ_mul es.length]
    have := advance_cost mono e t
    specialize ih e.x (advance a e t).value.1
    omega

def execute (emit : Contribution α) (es : List Event) :=
  (schedule es).bind fun s => sweep emit s.1 (start s.2) (.fill 0) s.2

def budget (m : ℕ) := m * (Nat.clog 2 m + 4 * Nat.clog 2 (2*m) + 1)

theorem execute_cost (emit : Contribution α) (es : List Event) :
    (execute emit es).cost ≤ budget es.length := by
  have s := schedule_spec es
  have h := sweep_cost emit s.mono (start (schedule es).value.2) (.fill 0) (schedule es).value.2
  rw [s.height,s.perm.length_eq] at h
  refine (Nat.add_le_add (schedule_cost es) h).trans ?_
  unfold budget
  exact le_of_eq (by ring)

end AlgorithmAnalysis.SlabSweep
