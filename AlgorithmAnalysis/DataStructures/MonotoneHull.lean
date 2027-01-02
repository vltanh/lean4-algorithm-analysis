module
public import AlgorithmAnalysis.Core.Joint
public import AlgorithmAnalysis.Core.Minimize
public import AlgorithmAnalysis.DataStructures.Deque
public import AlgorithmAnalysis.DataStructures.LiChao
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# A monotone lower envelope

Insert integer lines in nonincreasing slope order and query at
nondecreasing coordinates. Intersections are compared by products.
A back deletion is valid everywhere. A front deletion uses the last
query as the lower bound for future coordinates.
-/

@[expose] public section
namespace AlgorithmAnalysis.MonotoneHull
open LiChao Minimize

def turn (a b c : Line) : ℤ :=
  (c.offset-b.offset)*(a.slope-b.slope) - (b.offset-a.offset)*(b.slope-c.slope)

theorem turn_eval (a b c : Line) (x : ℤ) :
    turn a b c = (eval c x-eval b x)*(a.slope-b.slope) -
      (eval b x-eval a x)*(b.slope-c.slope) := by
  unfold turn eval
  ring

variable {a b c : Line} {x y : ℤ} {xs ys zs : List Line}

theorem middle (ab : b.slope < a.slope) (bc : c.slope ≤ b.slope)
    (gone : turn a b c ≤ 0) (x : ℤ) :
    eval a x ≤ eval b x ∨ eval c x ≤ eval b x := by
  rw [turn_eval _ _ _ x] at gone
  by_contra! h
  have p := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr ab)
  have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.1.le) (sub_nonneg.mpr bc)
  omega

theorem rises (ab : b.slope < a.slope) (bc : c.slope < b.slope)
    (keep : 0 < turn a b c) (le : eval a x ≤ eval b x) :
    eval b x < eval c x := by
  rw [turn_eval _ _ _ x] at keep
  by_contra! h
  have p := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr ab.le)
  have q := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr bc.le)
  omega

theorem persists (ab : b.slope < a.slope) (le : eval b x ≤ eval a x)
    (xy : x ≤ y) : eval b y ≤ eval a y := by
  have p := mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr xy)
  have e : eval a y - eval b y = eval a x - eval b x + (a.slope-b.slope)*(y-x) := by
    unfold eval
    ring
  omega

def Convex : List Line → Prop
  | [] | [_] => True
  | a::b::ys => b.slope < a.slope ∧ (∀ c t, ys = c::t → 0 < turn a b c) ∧ Convex (b::ys)

theorem Convex.prefix (h : Convex (xs ++ ys)) : Convex xs := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
    cases xs with
    | nil => trivial
    | cons v xs =>
      rw [List.cons_append,List.cons_append,Convex] at h
      rw [Convex]
      exact ⟨h.1,fun w t e => h.2.1 w (t++ys) (by rw [e]; rfl),ih h.2.2⟩

theorem Convex.append (h : Convex xs)
    (slope : ∀ t b, xs = t ++ [b] → c.slope < b.slope)
    (angle : ∀ t a b, xs = t ++ [a,b] → 0 < turn a b c) : Convex (xs ++ [c]) := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
    cases xs with
    | nil =>
      rw [List.singleton_append,Convex]
      exact ⟨slope [] u rfl,by simp,trivial⟩
    | cons v xs =>
      rw [List.cons_append,List.cons_append,Convex]
      rw [Convex] at h
      refine ⟨h.1,?_,ih h.2.2 (fun t b e => slope (u::t) b (by rw [e]; rfl))
        (fun t a b e => angle (u::t) a b (by rw [e]; rfl))⟩
      intro d t eq
      cases xs with
      | nil => cases eq; exact angle [] u v rfl
      | cons z xs => cases eq; exact h.2.1 _ xs rfl

theorem Convex.lowest (h : Convex (a::b::xs)) (le : eval a x ≤ eval b x) :
    ∀ f ∈ a::b::xs, eval a x ≤ eval f x := by
  induction xs generalizing a b with
  | nil => simpa using le
  | cons c xs ih =>
    rw [Convex] at h
    have s := h.2.2
    rw [Convex] at s
    have lt := rises h.1 s.1 (h.2.1 _ _ rfl) le
    intro f m
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact le.trans (ih h.2.2 lt.le f m)

structure Covers (lo : ℤ) (xs ys : List Line) : Prop where
  sub : xs ⊆ ys
  dominates : ∀ x ≥ lo, ∀ f ∈ ys, ∃ g ∈ xs, eval g x ≤ eval f x

variable {lo : ℤ}

theorem Covers.refl (lo : ℤ) (xs : List Line) : Covers lo xs xs :=
  ⟨fun _ m => m,fun _ _ a m => ⟨a,m,le_rfl⟩⟩

theorem Covers.trans (h : Covers lo xs ys) (k : Covers lo ys zs) : Covers lo xs zs := by
  refine ⟨h.sub.trans k.sub,?_⟩
  intro t b f m
  obtain ⟨g,m',le⟩ := k.dominates t b f m
  obtain ⟨p,m'',le'⟩ := h.dominates t b g m'
  exact ⟨p,m'',le'.trans le⟩

theorem Covers.later (h : Covers lo xs ys) (b : lo ≤ x) : Covers x xs ys :=
  ⟨h.sub,fun y hy => h.dominates y (b.trans hy)⟩

theorem Covers.cons (h : Covers lo xs ys) (c : Line) : Covers lo (c::xs) (c::ys) := by
  refine ⟨List.cons_subset_cons _ h.sub,?_⟩
  intro t b f m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,.head _,le_rfl⟩
  obtain ⟨g,m',le⟩ := h.dominates t b f m
  exact ⟨g,.tail _ m',le⟩

theorem covers_remove (sub : xs ⊆ ys) (missing : ∀ f ∈ ys, f = b ∨ f ∈ xs)
    (dom : ∀ x ≥ lo, ∃ g ∈ xs, eval g x ≤ eval b x) : Covers lo xs ys := by
  refine ⟨sub,?_⟩
  intro x hx f m
  rcases missing f m with rfl|m
  · exact dom x hx
  exact ⟨f,m,le_rfl⟩

abbrev Queue := Deque Line

def second (q : Queue) := q.data[q.first+1]?
def penultimate (q : Queue) :=
  if 2 ≤ q.size then q.data[q.first+(q.size-2)]? else none

theorem second_eq (q : Queue) : second q = q.entries.tail.head? := by
  rw [second,Deque.entries,← List.drop_one,List.drop_drop,List.head?_drop,Array.getElem?_toList]

theorem penultimate_eq (q : Queue) : penultimate q = q.entries.dropLast.getLast? := by
  rw [List.getLast?_eq_getElem?,List.getElem?_dropLast,List.length_dropLast,Deque.length,
    Nat.sub_sub,show 1+1=2 from rfl]
  have : q.size-2 < q.size-1 ↔ 2 ≤ q.size := by omega
  simp only [this,penultimate,Deque.entries,List.getElem?_drop,Array.getElem?_toList]

theorem back_less {q : Queue} (h : q.back = some b) : q.popBack.value.size < q.size := by
  obtain ⟨ys,e⟩ := List.getLast?_eq_some_iff.mp (q.back_eq.symm.trans h)
  rw [← Deque.length,← Deque.length,q.popBack_spec.1,e]
  simp

theorem front_less {q : Queue} (h : q.front = some b) : q.popFront.value.size < q.size := by
  obtain ⟨ys,e⟩ := List.head?_eq_some_iff.mp (q.front_eq.symm.trans h)
  rw [← Deque.length,← Deque.length,q.popFront_spec.1,e]
  simp

inductive Event where | inspect | copy
  deriving DecidableEq, Repr

abbrev Operation := Joint Event Queue

def stop (q : Queue) : Operation := .tick .inspect q

def pop (r : Measured Deque.Copy Queue) (t : Operation) : Operation :=
  ⟨t.value,fun
    | .inspect => 1+t.cost .inspect
    | .copy => r.cost+t.cost .copy⟩

inductive Action where | skip | push | remove

def decideBack (b c : Line) (prev : Option Line) : Action :=
  if c.slope = b.slope then
    if b.offset ≤ c.offset then .skip else .remove
  else match prev with
    | none => .push
    | some a => if 0 < turn a b c then .push else .remove

def insert (c : Line) (q : Queue) : Operation :=
  match _h : q.back with
  | none => stop (q.push c)
  | some b =>
    match decideBack b c (penultimate q) with
    | .push => stop (q.push c)
    | .skip => stop q
    | .remove =>
      let r := q.popBack
      pop r (insert c r.value)
termination_by q.size
decreasing_by exact back_less _h

def advance (x : ℤ) (q : Queue) : Operation :=
  match _h : q.front with
  | none => stop q
  | some a =>
    match second q with
    | none => stop q
    | some b =>
      if eval a x < eval b x then stop q else
        let r := q.popFront
        pop r (advance x r.value)
termination_by q.size
decreasing_by exact front_less _h

theorem Convex.suffix (h : Convex (xs ++ ys)) : Convex ys := by
  induction xs with
  | nil => exact h
  | cons f xs ih =>
    rw [List.cons_append] at h
    apply ih
    cases e : xs ++ ys with
    | nil => trivial
    | cons g zs =>
      rw [e,Convex] at h
      exact h.2.2

theorem push_pair (h : Convex (xs ++ [b])) (lt : c.slope < b.slope)
    (keep : ∀ a, xs.getLast? = some a → 0 < turn a b c) :
    Convex (xs ++ [b] ++ [c]) := by
  apply h.append
  · intro t v eq
    have : b = v := by simpa using congrArg List.getLast? eq
    exact this ▸ lt
  · intro t u v eq
    have e : b = v := by simpa using congrArg List.getLast? eq
    subst v
    have pre : xs = t ++ [u] := by
      apply List.append_cancel_right (bs := [b])
      simpa only [List.append_assoc,List.singleton_append] using eq
    exact keep u (by simp [pre])

theorem decide_spec (lo : ℤ) (h : Convex (xs ++ [b])) (bc : c.slope ≤ b.slope) :
    match decideBack b c xs.getLast? with
    | .push => Convex ((xs ++ [b]) ++ [c])
    | .skip => Covers lo (xs ++ [b]) (c::(xs ++ [b]))
    | .remove => Covers lo (c::xs) (c::(xs ++ [b])) := by
  unfold decideBack
  by_cases same : c.slope = b.slope
  · rw [ite_eq_left same]
    by_cases le : b.offset ≤ c.offset
    · rw [ite_eq_left le]
      refine covers_remove (b := c) (List.subset_cons_of_subset _ (List.Subset.refl _))
        (fun f m => List.mem_cons.mp m) ?_
      intro x _
      exact ⟨b,by simp,by simp [eval,same,le]⟩
    · rw [ite_eq_right le]
      refine covers_remove (b := b) (List.cons_subset_cons _ (List.subset_append_left _ _))
        (by simp; grind) ?_
      intro x _
      exact ⟨c,.head _,by simp [eval,same,le_of_not_ge le]⟩
  · rw [ite_eq_right same]
    have lt := lt_of_le_of_ne bc same
    cases prev : xs.getLast? with
    | none => exact push_pair h lt (by simp [prev])
    | some a =>
      dsimp only
      by_cases keep : 0 < turn a b c
      · rw [ite_eq_left keep]
        exact push_pair h lt (by simpa [prev] using keep)
      · rw [ite_eq_right keep]
        obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp prev
        rw [List.append_assoc,List.singleton_append] at h
        have pair := h.suffix
        rw [Convex] at pair
        refine covers_remove (b := b) (List.cons_subset_cons _ (List.subset_append_left _ _))
          (by simp; grind) ?_
        intro x _
        rcases middle pair.1 bc (le_of_not_gt keep) x with cheap|cheap
        · exact ⟨a,by simp,cheap⟩
        · exact ⟨c,.head _,cheap⟩

structure Budget (q : Queue) (z : Operation) (added : ℕ) : Prop where
  inspections : z.cost .inspect + z.value.size ≤ q.size + added + 1
  copies : z.cost .copy + z.value.first + z.value.size ≤ q.first + q.size + added

variable {q : Queue} {z : Operation} {n : ℕ}

theorem budget_stop (q : Queue) (n : ℕ) : Budget q (stop q) n := by
  constructor <;> simp [stop,Joint.tick,Joint.atEvent]
  omega

theorem budget_push (q : Queue) (c : Line) : Budget q (stop (q.push c)) 1 := by
  have grows : (q.push c).size = q.size+1 := by
    rw [← Deque.length,Deque.push_eq]
    simp [Deque.length]
  constructor <;> simp [stop,Joint.tick,Joint.atEvent,grows]
  omega
  simp [Deque.push,Nat.add_assoc]

theorem Budget.back (h : Budget q.popBack.value z n) (e : q.back = some b) :
    Budget q (pop q.popBack z) n := by
  have m := back_less e
  have k := q.popBack_spec.2
  obtain ⟨a,d⟩ := h
  constructor <;> simp only [pop] <;> omega

theorem Budget.front (h : Budget q.popFront.value z n) (e : q.front = some b) :
    Budget q (pop q.popFront z) n := by
  have m := front_less e
  have k := q.popFront_spec.2
  obtain ⟨a,d⟩ := h
  constructor <;> simp only [pop] <;> omega

structure Inserted (lo : ℤ) (c : Line) (q : Queue) (z : Operation) : Prop where
  convex : Convex z.value.entries
  covers : Covers lo z.value.entries (c::q.entries)
  cost : Budget q z 1

theorem accept (lo : ℤ) (h : Convex (q.entries ++ [c])) :
    Inserted lo c q (stop (q.push c)) := by
  refine ⟨by simpa [stop,Joint.tick,Joint.atEvent,Deque.push_eq] using h,?_,budget_push _ _⟩
  have mem (f : Line) : f ∈ (stop (q.push c)).value.entries ↔ f ∈ c::q.entries := by
    simp [stop,Joint.tick,Joint.atEvent,Deque.push_eq,or_comm]
  exact ⟨fun {f} m => (mem f).mp m,fun _ _ f m => ⟨f,(mem f).mpr m,le_rfl⟩⟩

theorem insert_spec {q : Queue} (lo : ℤ) (h : Convex q.entries) (slope : ∀ a ∈ q.entries, c.slope ≤ a.slope) :
    Inserted lo c q (insert c q) := by
  rw [insert]
  cases e : q.back with
  | none =>
    have nil := List.getLast?_eq_none_iff.mp (q.back_eq.symm.trans e)
    exact accept lo (by rw [nil]; trivial)
  | some b =>
    obtain ⟨ys,eq⟩ := List.getLast?_eq_some_iff.mp (q.back_eq.symm.trans e)
    have t : Convex (ys ++ [b]) := eq ▸ h
    have d := decide_spec lo t (slope b (by simp [eq]))
    have prev : penultimate q = ys.getLast? := by simp [penultimate_eq,eq]
    simp only [prev]
    cases act : decideBack b c ys.getLast? <;> rw [act] at d
    · exact ⟨h,by rw [← eq] at d; exact d,budget_stop _ _⟩
    · exact accept lo (by rw [eq]; exact d)
    · have front : q.popBack.value.entries = ys := by simp [q.popBack_spec.1,eq]
      have ih := insert_spec (q := q.popBack.value) lo
        (by rw [front]; exact t.prefix)
        (fun a m => slope a (by rw [front] at m; simp [eq,m]))
      refine ⟨ih.convex,ih.covers.trans ?_,ih.cost.back e⟩
      rw [front,eq]
      exact d
termination_by q.size
decreasing_by exact back_less e

abbrev Minimum (x : ℤ) (xs : List Line) := Optimal (fun f => eval f x) (· ∈ xs)

structure Advanced (x : ℤ) (q : Queue) (z : Operation) : Prop where
  convex : Convex z.value.entries
  covers : Covers x z.value.entries q.entries
  best : Minimum x q.entries z.value.front
  cost : Budget q z 0

theorem ready (h : Convex q.entries)
    (best : Minimum x q.entries q.entries.head?) : Advanced x q (stop q) :=
  ⟨h,Covers.refl x _,by rw [← q.front_eq] at best; exact best,budget_stop _ _⟩

theorem advance_spec {q : Queue} (x : ℤ) (h : Convex q.entries) : Advanced x q (advance x q) := by
  rw [advance]
  cases e : q.front with
  | none =>
    have nil := List.head?_eq_none_iff.mp (q.front_eq.symm.trans e)
    apply ready h
    rw [nil]
    exact ⟨by simp,by simp⟩
  | some a =>
    obtain ⟨ys,eq⟩ := List.head?_eq_some_iff.mp (q.front_eq.symm.trans e)
    have t : Convex (a::ys) := eq ▸ h
    simp only [second_eq,eq,List.tail_cons]
    cases ys with
    | nil =>
      apply ready h
      rw [eq]
      exact ⟨by simp,by simp⟩
    | cons b ys =>
      simp only [List.head?_cons]
      split
      next cheap =>
        apply ready h
        rw [eq]
        exact ⟨by simp +contextual,fun f m => ⟨_,rfl,t.lowest cheap.le f m⟩⟩
      next high =>
        rw [Convex] at t
        have front : q.popFront.value.entries = b::ys := by rw [q.popFront_spec.1,eq]; rfl
        have ih := advance_spec (q := q.popFront.value) x (by rw [front]; exact t.2.2)
        have lift : Covers x q.popFront.value.entries q.entries := by
          rw [eq,front]
          exact covers_remove (b := a) (List.subset_cons_of_subset _ (List.Subset.refl _))
            (fun f m => List.mem_cons.mp m) (fun y le =>
              ⟨b,.head _,persists t.1 (le_of_not_gt high) le⟩)
        exact ⟨ih.convex,ih.covers.trans lift,
          ih.best.transfer (fun _ m => lift.sub m) (lift.dominates x le_rfl),ih.cost.front e⟩
termination_by q.size
decreasing_by exact front_less e

structure Valid (lo : ℤ) (xs : List Line) (q : Queue) : Prop where
  convex : Convex q.entries
  covers : Covers lo q.entries xs

theorem empty (lo : ℤ) : Valid lo [] Deque.empty :=
  ⟨by change Convex []; trivial,Covers.refl _ []⟩

theorem Valid.inserted (h : Valid lo xs q) (slope : ∀ a ∈ xs, c.slope ≤ a.slope) :
    Valid lo (c::xs) (insert c q).value ∧ Budget q (insert c q) 1 := by
  have t := insert_spec (c := c) lo h.convex (fun a m => slope a (h.covers.sub m))
  exact ⟨⟨t.convex,t.covers.trans (h.covers.cons c)⟩,t.cost⟩

theorem Valid.advanced (h : Valid lo xs q) (le : lo ≤ x) :
    Valid x xs (advance x q).value ∧ Minimum x xs (advance x q).value.front ∧
      Budget q (advance x q) 0 := by
  have t := advance_spec x h.convex
  exact ⟨⟨t.convex,t.covers.trans (h.covers.later le)⟩,
    t.best.transfer (fun _ m => h.covers.sub m) (h.covers.dominates x le),t.cost⟩

inductive Request where
  | add (c : Line)
  | ask (x : ℤ)
  deriving Repr

def Legal : ℤ → List Line → List Request → Prop
  | _,_,[] => True
  | lo,fs,.add c::ops => (∀ a ∈ fs, c.slope ≤ a.slope) ∧ Legal lo (c::fs) ops
  | lo,fs,.ask x::ops => lo ≤ x ∧ Legal x fs ops

def Answers : List Line → List Request → List (Option Line) → Prop
  | _,[],out => out = []
  | fs,.add c::ops,out => Answers (c::fs) ops out
  | fs,.ask x::ops,out => ∃ y ys, out = y::ys ∧ Minimum x fs y ∧ Answers fs ops ys

def additions : List Request → ℕ
  | [] => 0
  | .add _::ops => 1 + additions ops
  | .ask _::ops => additions ops

def run (q : Queue) : List Request → Joint Event (List (Option Line))
  | [] => .pure []
  | .add c::ops => (insert c q).bind (fun t => run t ops)
  | .ask x::ops => (advance x q).bind (fun t => (run t ops).map (t.front :: ·))

theorem run_spec (ops : List Request) (h : Valid lo xs q) (legal : Legal lo xs ops) :
    let r := run q ops
    Answers xs ops r.value ∧ r.cost .inspect ≤ q.size + ops.length + additions ops ∧
      r.cost .copy ≤ q.first + q.size + additions ops := by
  induction ops generalizing lo xs q with
  | nil => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons op ops ih =>
    cases op with
    | add c =>
      rw [Legal] at legal
      obtain ⟨ok,a,b⟩ := h.inserted legal.1
      obtain ⟨ans,d,e⟩ := ih ok legal.2
      simp only [run,Joint.bind,Pi.add_apply,Answers,additions,List.length_cons]
      exact ⟨ans,by omega,by omega⟩
    | ask x =>
      rw [Legal] at legal
      obtain ⟨ok,best,a,b⟩ := h.advanced legal.1
      obtain ⟨ans,d,e⟩ := ih ok legal.2
      simp only [run,Joint.bind,Joint.map,Pi.add_apply,Answers,additions,List.length_cons]
      exact ⟨⟨_,_,rfl,best,ans⟩,by omega,by omega⟩

def solve := run Deque.empty

theorem solve_spec (ops : List Request) (legal : Legal lo [] ops) :
    let r := solve ops
    Answers [] ops r.value ∧ r.cost .inspect ≤ ops.length + additions ops ∧
      r.cost .copy ≤ additions ops := by
  simpa [solve,Deque.empty,Deque.size] using run_spec ops (empty lo) legal

end AlgorithmAnalysis.MonotoneHull
