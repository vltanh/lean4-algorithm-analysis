module
public import AlgorithmAnalysis.DataStructures.Deque
public import AlgorithmAnalysis.Sequences.Windows
public import AlgorithmAnalysis.Core.Joint

/-!
# Sliding extrema by a monotone deque

Candidates are indexed by their position in the input. At the rear,
a new minimum candidate displaces older keys at least as large. At the
front, an entry leaves when its index expires. A candidate discarded at
the rear cannot improve any later window containing it.

The counters distinguish key comparisons from entries copied when the
deque compacts its array. Index arithmetic and runtime resizing are separate.
-/
@[expose] public section
namespace AlgorithmAnalysis.MonotoneWindow
open Windows

inductive Event where | test | copy
  deriving DecidableEq, Repr

abbrev Entry (α : Type) := Nat × α
abbrev Queue (α : Type) := Deque (Entry α)

variable {α : Type}

theorem shrinks (q : Queue α) {y : Entry α} (h : q.back = some y) :
    q.popBack.value.size < q.size := by
  rw [Deque.back_eq,List.getLast?_eq_some_iff] at h
  obtain ⟨ys,eq⟩ := h
  rw [← Deque.length,← Deque.length,q.popBack_spec.1,eq]
  simp

variable [LinearOrder α]

/-- On a tie, retain the younger candidate. -/
def insert (p : Entry α) (q : Queue α) : Joint Event (Queue α) :=
  match _h : q.back with
  | none => .pure (q.push p)
  | some y =>
    if y.2 < p.2 then Joint.tick .test (q.push p) else
      let r := q.popBack
      let t := insert p r.value
      ⟨t.value, fun
        | .test => 1 + t.cost .test
        | .copy => r.cost + t.cost .copy⟩
termination_by q.size
decreasing_by exact shrinks q _h

def Earlier (a b : Entry α) := a.1 < b.1 ∧ a.2 < b.2

structure Ordered (lo hi : Nat) (xs : List (Entry α)) : Prop where
  range : ∀ p ∈ xs, lo ≤ p.1 ∧ p.1 < hi
  sorted : xs.Pairwise Earlier

/-- Minimum among the candidates that have not expired at a future start. -/
def view (i : Nat) (xs : List (Entry α)) :=
  reduce min ((xs.filter (fun p => i ≤ p.1)).map Prod.snd)

variable {lo hi : Nat} {xs : List (Entry α)} {q : Queue α} {p y : Entry α}

theorem Ordered.space (h : Ordered lo hi xs) (le : lo ≤ hi) :
    lo + xs.length ≤ hi := by
  induction xs generalizing lo with
  | nil => simpa using le
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h.sorted
    obtain ⟨l,r⟩ := h.range a (by simp)
    have t := ih (lo := a.1+1)
      ⟨fun b m => ⟨(first b m).1, (h.range b (by simp [m])).2⟩,tail⟩ r
    rw [List.length_cons]
    omega

theorem Ordered.read (h : Ordered lo hi xs) : view lo xs = xs.head?.map Prod.snd := by
  have all : xs.filter (fun p => lo ≤ p.1) = xs :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true (h.range a ha).1
  rw [view,all,reduce_min,List.min?_eq_head?,List.head?_map]
  exact List.pairwise_map.mpr (h.sorted.imp fun e => min_eq_left (le_of_lt e.2))

theorem hidden (t : y.1 < p.1) (k : p.2 ≤ y.2) (i : Nat) (s : List (Entry α)) :
    view i ((s ++ [y]) ++ [p]) = view i (s ++ [p]) := by
  by_cases e : i ≤ y.1
  · have a : i ≤ p.1 := by omega
    simp only [view,List.append_assoc,List.singleton_append,List.filter_append,
      List.filter_cons,decide_eq_true e,decide_eq_true a,ite_true,List.filter_nil,
      List.map_append,List.map_cons,List.map_nil,reduce_append]
    simp [reduce,Option.merge,min_eq_right k]
  · simp [view,e]

theorem Ordered.push (h : Ordered lo p.1 xs) (le : lo ≤ p.1)
    (all : ∀ a ∈ xs, a.2 < p.2) :
    Ordered lo (p.1+1) (xs ++ [p]) := by
  constructor
  · intro a m
    rcases List.mem_append.mp m with m|m
    · exact ⟨(h.range a m).1, Nat.lt_succ_of_lt (h.range a m).2⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨le,Nat.lt_succ_self _⟩
  · refine List.pairwise_append.mpr ⟨h.sorted, by simp, ?_⟩
    intro a m b bm
    obtain rfl := List.mem_singleton.mp bm
    exact ⟨(h.range a m).2,all _ m⟩

structure Inserted (p : Entry α) (lo : Nat) (q : Queue α) (t : Joint Event (Queue α)) : Prop where
  valid : Ordered lo (p.1+1) t.value.entries
  future : ∀ i, view i t.value.entries = view i (q.entries ++ [p])
  positive : 0 < t.value.size
  growth : t.value.size ≤ q.size + 1
  tests : t.cost .test + t.value.size =
    q.size + if t.value.size = 1 then 1 else 2
  copies : t.cost .copy + t.value.first ≤ q.first
  newest : t.value.back = some p
  retained : 1 < t.value.size → t.value.front = q.front

theorem insert_spec {q : Queue α} (h : Ordered lo p.1 q.entries) (le : lo ≤ p.1) :
    Inserted p lo q (insert p q) := by
  have grew : (q.push p).size = q.size + 1 := by
    rw [← Deque.length,Deque.push_eq]
    simp [Deque.length]
  rw [insert]
  cases e : q.back with
  | none =>
    have nil := List.getLast?_eq_none_iff.mp (q.back_eq.symm.trans e)
    have zero : q.size = 0 := by rw [← Deque.length,nil]; rfl
    have ordered := h.push le (by simp [nil])
    simp only [Joint.pure]
    exact ⟨by rw [q.push_eq]; exact ordered, by simp [Deque.push_eq],
      by simp [grew], grew.le, by simp [grew,zero], by simp [Deque.push],
      by rw [Deque.back_eq]; exact List.getLast?_eq_some_iff.mpr ⟨_,q.push_eq p⟩,
      by simp [grew,zero]⟩
  | some a =>
    obtain ⟨s,eq⟩ := List.getLast?_eq_some_iff.mp (q.back_eq.symm.trans e)
    have ord : Ordered lo p.1 (s ++ [a]) := eq ▸ h
    have len : q.size = s.length+1 := by rw [← Deque.length,eq]; simp
    have earlier := List.pairwise_append.mp ord.sorted
    by_cases k : a.2 < p.2
    · have all : ∀ b ∈ q.entries, b.2 < p.2 := by
        rw [eq]
        intro b hb
        rcases List.mem_append.mp hb with m|m
        · exact lt_trans (earlier.2.2 b m a (by simp)).2 k
        · simpa [List.mem_singleton.mp m] using k
      simp only [ite_eq_left k]
      refine ⟨by rw [Joint.tick_value, q.push_eq]; exact h.push le all,
        by simp [Deque.push_eq], by simp [grew], by simp [grew], ?_, ?_, ?_, ?_⟩
      · simp [grew,len]; omega
      · simp [Deque.push]
      · rw [Joint.tick_value, Deque.back_eq]
        exact List.getLast?_eq_some_iff.mpr ⟨_,q.push_eq p⟩
      · intro _
        rw [Joint.tick_value,Deque.front_eq,q.push_eq,Deque.front_eq,eq]
        cases s <;> rfl
    · have popped : q.popBack.value.entries = s := by rw [q.popBack_spec.1,eq]; simp
      have prev : Ordered lo p.1 q.popBack.value.entries := by
        rw [popped]
        exact ⟨fun b m => ord.range b (List.mem_append_left _ m),earlier.1⟩
      have small : q.popBack.value.size = s.length := by rw [← Deque.length,popped]
      have next := insert_spec prev le
      simp only [ite_eq_right k]
      refine ⟨next.valid,?_,next.positive,?_,?_,?_,next.newest,?_⟩
      · intro i
        dsimp only
        rw [next.future, popped, eq]
        exact (hidden (ord.range a (by simp)).2 (le_of_not_gt k) i s).symm
      · have bound := next.growth
        dsimp only
        omega
      · have c := next.tests
        dsimp only
        omega
      · have c := next.copies
        have paid := q.popBack_spec.2
        dsimp only
        omega
      · intro size
        dsimp only at size ⊢
        rw [next.retained size,Deque.front_eq,popped,Deque.front_eq,eq]
        cases s with
        | nil =>
          have := next.growth
          simp only [List.length_nil] at small
          omega
        | cons => rfl
termination_by q.size
decreasing_by exact shrinks q e

variable {past : List α}

structure Valid (lo : Nat) (past : List α) (q : Queue α) : Prop where
  order : Ordered lo (lo + past.length) q.entries
  suffix : ∀ d, view (lo+d) q.entries = reduce min (past.drop d)

theorem Valid.front (h : Valid lo past q) :
    q.front.map Prod.snd = reduce min past := by
  simpa [Deque.front_eq,h.order.read] using h.suffix 0

theorem Valid.capacity (h : Valid lo past q) : q.data.size ≤ 2 * past.length := by
  have c := h.order.space (by omega)
  rw [Deque.length] at c
  have := q.slots
  omega

theorem Valid.add (h : Valid lo past q) (x : α) :
    Valid lo (past ++ [x]) (insert (lo + past.length,x) q).value := by
  have t := insert_spec (p := (lo+past.length,x)) h.order (by simp)
  refine ⟨by simpa [Nat.add_assoc] using t.valid, ?_⟩
  intro d
  rw [t.future]
  by_cases e : d ≤ past.length
  · rw [List.drop_append_of_le_length e, reduce_append, ← h.suffix d]
    simp [view,reduce_append,e]
  · have a : past.drop d = [] := List.drop_eq_nil_of_le (by omega)
    have b : (past ++ [x]).drop d = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [view,List.filter_append,e,b]
    simpa [view,a] using h.suffix d

def expire (lo : Nat) (q : Queue α) : Measured Deque.Copy (Queue α) :=
  if q.front.map Prod.fst = some lo then q.popFront else .pure q

omit [LinearOrder α] in
theorem expire_cost (lo : Nat) (q : Queue α) :
    (expire lo q).cost + (expire lo q).value.first ≤ q.first + 1 ∧
    (expire lo q).value.size ≤ q.size := by
  unfold expire
  split
  · refine ⟨q.popFront_spec.2, ?_⟩
    rw [← Deque.length, ← Deque.length, q.popFront_spec.1]
    simp
  · simp [Measured.pure]

theorem Ordered.advance (h : Ordered lo hi q.entries) :
    Ordered (lo+1) hi (expire lo q).value.entries ∧
    ∀ i > lo, view i (expire lo q).value.entries = view i q.entries := by
  unfold expire
  rw [Deque.front_eq]
  cases eq : q.entries with
  | nil =>
    simp [Measured.pure,eq]
    exact ⟨by simp,by simp⟩
  | cons a s =>
    rw [eq] at h
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h.sorted
    have low := (h.range a (by simp)).1
    have later (b) (m : b ∈ s) : lo+1 ≤ b.1 ∧ b.1 < hi :=
      ⟨lt_of_le_of_lt low (first b m).1, (h.range b (by simp [m])).2⟩
    by_cases e : a.1 = lo
    · simp only [List.head?_cons,Option.map_some,e,ite_true,q.popFront_spec.1,eq,List.tail_cons]
      refine ⟨⟨later,tail⟩,?_⟩
      intro i lt
      simp [view,e,not_le.mpr lt]
    · simp only [List.head?_cons,Option.map_some,Option.some.injEq,e,ite_false,Measured.pure,eq]
      refine ⟨⟨?_,h.sorted⟩,fun _ _ => trivial⟩
      intro b m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨by omega,(h.range b (by simp)).2⟩
      · exact later b m

theorem Valid.remove (h : Valid lo past q) (full : 0 < past.length) :
    Valid (lo+1) past.tail (expire lo q).value := by
  obtain ⟨ord,next⟩ := h.order.advance
  have e : lo+1+past.tail.length = lo+past.length := by rw [List.length_tail]; omega
  refine ⟨by rw [e]; exact ord, ?_⟩
  intro d
  rw [next _ (by omega),Nat.add_assoc,h.suffix]
  simp [Nat.add_comm]

/-- With no live entries the first insertion is free. With just one,
the next insertion costs at most one comparison. -/
def budget (live n : Nat) :=
  if live = 0 then 2*n - 3 else 2*n + live - 2

theorem Inserted.pay {t : Joint Event (Queue α)} (h : Inserted p lo q t)
    (n left : Nat) (le : left ≤ t.value.size) :
    t.cost .test + budget left n ≤ budget q.size (n+1) := by
  have pos := h.positive
  have grew := h.growth
  have charge := h.tests
  unfold budget
  split_ifs at * <;> omega

def run (lo next need : Nat) (q : Queue α) : List α → Joint Event (List (Option α))
  | [] => .pure []
  | x :: xs => (insert (next,x) q).bind fun t =>
    match need with
    | k+1 => run lo (next+1) k t xs
    | 0 => (Joint.atEvent .copy (expire lo t)).bind fun r =>
      (run (lo+1) (next+1) 0 r xs).map (t.front.map Prod.snd :: ·)

theorem run_spec (h : Valid lo past q) (need : Nat) (xs : List α) :
    let z := run lo (lo + past.length) need q xs
    z.value = slices (reduce min) (past.length + need) (past ++ xs) ∧
    z.cost .test ≤ budget q.size xs.length ∧
    z.cost .copy ≤ q.first + (xs.length - need) := by
  induction xs generalizing lo past q need with
  | nil =>
    rw [List.append_nil,slices_short _ _ (by omega)]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons x xs ih =>
    let t := insert (lo+past.length,x) q
    have inserted : Inserted (lo+past.length,x) lo q t :=
      insert_spec h.order (by simp)
    have paid := inserted.copies
    have valid := h.add x
    have len : (past ++ [x]).length = past.length + 1 := by simp
    cases need with
    | succ k =>
      obtain ⟨answer,tests,copies⟩ := ih valid k
      rw [len,← Nat.add_assoc] at answer tests copies
      have step := inserted.pay xs.length _ (Nat.le_refl _)
      simp only [run,Joint.bind,Pi.add_apply,List.length_cons]
      refine ⟨answer.trans ?_,Nat.le_trans (Nat.add_le_add_left tests _) step,?_⟩
      · rw [show past.length + 1 + k = past.length + (k+1) by omega]
        simp
      · unfold t at paid
        omega
    | zero =>
      have popped := valid.remove (by simp)
      obtain ⟨answer,tests,copies⟩ := ih popped 0
      have same : (past ++ [x]).tail.length = past.length := by simp
      rw [same,show lo+1+past.length = lo+past.length+1 by omega] at answer tests copies
      obtain ⟨move,smaller⟩ := expire_cost lo t.value
      have step := inserted.pay xs.length _ smaller
      simp only [run,Joint.bind,Joint.map,Joint.atEvent,Pi.add_apply,Pi.single_apply,
        List.length_cons,Nat.add_zero,valid.front,answer,slices_full]
      refine ⟨trivial,?_,?_⟩
      · simp only [reduceCtorEq,ite_false,Nat.zero_add]
        exact Nat.le_trans (Nat.add_le_add_left tests _) step
      · simp only [ite_true]
        unfold t at paid move
        omega

/-- A zero width gives an empty output without inspecting any keys. -/
def minima (width : Nat) (xs : List α) : Joint Event (List (Option α)) :=
  match width with
  | 0 => .pure []
  | k+1 => run 0 0 k .empty xs

def maxima (width : Nat) (xs : List α) : Joint Event (List (Option α)) :=
  minima (α := αᵒᵈ) width xs

theorem initial : Valid 0 ([] : List α) .empty := by
  exact ⟨⟨by simp [Deque.entries,Deque.empty],by simp [Deque.entries,Deque.empty]⟩,
    by simp [view,Deque.entries,Deque.empty]⟩

theorem minima_spec (k : Nat) (xs : List α) :
    let z := minima (k+1) xs
    z.value = slices List.min? k xs ∧ z.cost .test ≤ 2*xs.length-3 ∧
      z.cost .copy ≤ xs.length-k := by
  have e : reduce (min : α → α → α) = List.min? := funext reduce_min
  simpa [minima,e,budget,Deque.empty,Deque.size] using run_spec initial k xs

theorem maxima_spec (k : Nat) (xs : List α) :
    let z := maxima (k+1) xs
    z.value = slices List.max? k xs ∧ z.cost .test ≤ 2*xs.length-3 ∧
      z.cost .copy ≤ xs.length-k := by
  have h := run_spec (α := αᵒᵈ) initial k xs
  have e : reduce (max : α → α → α) = List.max? := funext reduce_max
  refine ⟨?_,?_,?_⟩
  · rw [← e]
    exact h.1.trans (by rw [List.length_nil,Nat.zero_add]; rfl)
  · exact h.2.1
  · exact h.2.2.trans (Nat.zero_add _).le

theorem agrees (width : Nat) (xs : List α) :
    (minima width xs).value = (Windows.minima width xs).value ∧
    (maxima width xs).value = (Windows.maxima width xs).value := by
  cases width with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    exact ⟨(minima_spec k xs).1.trans (Windows.minima_spec k xs).1.symm,
      (maxima_spec k xs).1.trans (Windows.maxima_spec k xs).1.symm⟩

/-- The age of the minimum limits how many comparisons can still be charged
to the front. The timestamp is zero for an empty deque. -/
def stamp (q : Queue α) : Nat := (q.front.map Prod.fst).getD 0

def score (k : Nat) (q : Queue α) := k * q.size + stamp q

theorem Ordered.stamp_le (h : Ordered lo (hi+1) q.entries) : stamp q ≤ hi := by
  unfold stamp
  rw [Deque.front_eq]
  cases e : q.entries with
  | nil => exact Nat.zero_le _
  | cons a s =>
    rw [e] at h
    exact Nat.le_of_lt_succ (h.range a (by simp)).2

theorem Ordered.le_stamp (h : Ordered lo hi q.entries) (pos : 0 < q.size) :
    lo ≤ stamp q := by
  unfold stamp
  rw [Deque.front_eq]
  rw [← Deque.length] at pos
  cases e : q.entries with
  | nil => simp [e] at pos
  | cons a s =>
    rw [e] at h
    exact (h.range a (by simp)).1

omit [LinearOrder α] in
theorem stamp_eq {p : Entry α} (last : q.back = some p) (one : q.size = 1) :
    stamp q = p.1 := by
  obtain ⟨s,e⟩ := List.getLast?_eq_some_iff.mp (q.back_eq.symm.trans last)
  rw [← Deque.length,e] at one
  simp at one
  simp [stamp,Deque.front_eq,e,one]

theorem Inserted.score_le {t : Joint Event (Queue α)} (h : Inserted p lo q t)
    (k : Nat) (fits : p.1 ≤ lo + k) (low : lo ≤ stamp q) :
    k * t.cost .test + score k t.value ≤ k*2 + score k q := by
  unfold score
  rw [← Nat.add_assoc, ← Nat.mul_add,h.tests,Nat.mul_add]
  by_cases e : t.value.size = 1
  · rw [stamp_eq h.newest e,ite_eq_left e,Nat.mul_one,Nat.mul_two]
    omega
  · have many : 1 < t.value.size := by have := h.positive; omega
    rw [ite_eq_right e,stamp,h.retained many]
    unfold stamp
    omega

theorem Ordered.terminal (h : Ordered lo (hi+1) q.entries) (x : α)
    (last : q.back = some (hi,x)) (k : Nat) (fits : hi < lo+k) :
    k + hi ≤ score k q := by
  have pos : 0 < q.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (shrinks q last)
  unfold score
  by_cases one : q.size = 1
  · rw [stamp_eq last one,one,Nat.mul_one]
  · have bound := Nat.mul_le_mul_left k (show 2 ≤ q.size by omega)
    have low := h.le_stamp pos
    rw [Nat.mul_two] at bound
    omega

theorem Ordered.expiry (h : Ordered lo (hi+1) q.entries) (x : α)
    (last : q.back = some (hi,x)) (k : Nat) (fits : hi = lo+k) (hk : 0 < k) :
    (expire lo q).value.back = some (hi,x) ∧
      score k (expire lo q).value ≤ score k q := by
  have paid := h.advance.1
  by_cases e : q.front.map Prod.fst = some lo
  · simp only [expire,ite_eq_left e] at paid ⊢
    rw [Deque.front_eq] at e
    rw [Deque.back_eq] at last ⊢
    rw [q.popFront_spec.1]
    cases eq : q.entries with
    | nil => simp [eq] at last
    | cons a s =>
      rw [eq] at last
      simp only [List.head?_cons,Option.map_some,Option.some.injEq,eq] at e
      have ne : s ≠ [] := by
        rintro rfl
        simp at last
        subst a
        simp at e
        omega
      constructor
      · cases s with
        | nil => contradiction
        | cons => exact last
      · have l : stamp q = lo := by simp [stamp,Deque.front_eq,eq,e]
        have u := paid.stamp_le
        unfold score
        rw [l,← Deque.length,← Deque.length,q.popFront_spec.1,eq,List.tail_cons,List.length_cons,
          Nat.mul_succ]
        omega
  · rw [expire,ite_eq_right e]
    exact ⟨last,Nat.le_refl _⟩

def advance (lo need : Nat) (q : Queue α) :=
  if need = 0 then (expire lo q).value else q

def shift (lo need : Nat) := if need = 0 then lo+1 else lo

theorem run_step (lo next need : Nat) (q : Queue α) (x : α) (xs : List α) :
    let t := insert (next,x) q
    (run lo next need q (x::xs)).cost .test = t.cost .test +
      (run (shift lo need) (next+1) (need-1) (advance lo need t.value) xs).cost .test := by
  cases need <;> simp [run,Joint.bind,Joint.map,Joint.atEvent,advance,shift]

/-- The potential is the number of live entries times `k` plus the timestamp
at the front. An eviction decreases the first term by `k` and increases
the second by at most `k`, where `k` is one less than the window width. -/
theorem scaled {k : Nat} (hk : 0 < k) (i need : Nat)
    (fits : i+1+need = lo+k) (ord : Ordered lo (i+1) q.entries)
    (x : α) (last : q.back = some (i,x)) (xs : List α) :
    k * (run lo (i+1) need q xs).cost .test + k + i + xs.length ≤
      k * (2 * xs.length) + score k q := by
  induction xs generalizing lo i need q x with
  | nil =>
    simpa [run,Joint.pure] using ord.terminal x last k (by omega)
  | cons y ys ih =>
    have lo_le : lo ≤ i := by
      obtain ⟨s,e⟩ := List.getLast?_eq_some_iff.mp (q.back_eq.symm.trans last)
      exact (ord.range (i,x) (by simp [e])).1
    have pos : 0 < q.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (shrinks q last)
    let t := insert (i+1,y) q
    have added : Inserted (i+1,y) lo q t := insert_spec ord (by simp; omega)
    have charge := added.score_le k (by simp; omega) (ord.le_stamp pos)
    let r := advance lo need t.value
    have next : Ordered (shift lo need) (i+1+1) r.entries ∧
        r.back = some (i+1,y) ∧ score k r ≤ score k t.value := by
      by_cases zero : need = 0
      · simp only [r,shift,advance,zero,ite_true]
        exact ⟨added.valid.advance.1,added.valid.expiry y added.newest k (by simp; omega) hk⟩
      · simp only [r,shift,advance,zero,ite_false]
        exact ⟨added.valid,added.newest,le_rfl⟩
    have eq : i+1+1+(need-1) = shift lo need+k := by unfold shift; split <;> omega
    have rest := ih (i+1) (need-1) eq next.1 y next.2.1
    have drop := next.2.2
    rw [run_step,Nat.mul_add,List.length_cons,Nat.mul_succ,Nat.mul_add]
    unfold r t at rest drop charge
    omega

/-- For width greater than one, charge two comparisons per entry after the first
and subtract the ceiling of the remaining length divided by `width-1`. -/
def limit (width n : Nat) :=
  if width ≤ 1 then 0 else 2*(n-1) - ((n-1)+(width-2))/(width-1)

theorem singleton (i : Nat) (xs : List α) : (run i i 0 .empty xs).cost .test = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have one : insert (i,x) .empty = .pure (Deque.empty.push (i,x)) := by rw [insert]; rfl
    have out : advance i 0 (Deque.empty.push (i,x)) = .empty := by
      rw [advance,ite_eq_left rfl,expire,ite_eq_left (by rfl)]
      rfl
    rw [run_step,one]
    change 0 + (run (i+1) (i+1) 0 (advance i 0 (Deque.empty.push (i,x))) xs).cost .test = 0
    rw [out,ih]

theorem rounded {k n t : Nat} (hk : 0 < k) (h : k*t + n ≤ k*(2*n)) :
    t + (n+(k-1))/k ≤ 2*n := by
  have u := Nat.mul_div_le (n+(k-1)) k
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [Nat.mul_add,Nat.mul_succ]
  omega

theorem bound (width : Nat) (xs : List α) :
    (minima width xs).cost .test ≤ limit width xs.length := by
  match width, xs with
  | 0,_ => exact Nat.zero_le _
  | 1,_ => rw [minima,singleton]; exact Nat.zero_le _
  | k+2,[] => exact Nat.zero_le _
  | k+2,x::ys =>
    let q := Deque.empty.push (0,x)
    have one : insert (0,x) .empty = .pure q := by rw [insert]; rfl
    have ord : Ordered 0 1 q.entries := by
      rw [show q.entries = [(0,x)] by rfl]
      exact ⟨by simp, by simp⟩
    have charge := scaled (k := k+1) (by omega) 0 k (by omega) ord x rfl ys
    have paid : score (k+1) q = k+1 := by
      change (k+1) * 1 + 0 = k+1
      simp
    rw [paid] at charge
    simp only [Nat.zero_add,Nat.add_zero] at charge
    have cap := rounded (k := k+1) (n := ys.length)
      (t := (run 0 1 k q ys).cost .test) (by omega) (by omega)
    rw [minima,run_step,one]
    change 0 + (run 0 1 k q ys).cost .test ≤ limit _ _
    simp [limit]
    simp only [Nat.add_sub_cancel] at cap
    omega

/-- A low key followed by a plateau. A new low key arrives every `k` positions. -/
def pattern (a b : α) (k r : Nat) : Nat → List α
  | 0 => []
  | n+1 =>
    if r+1 = k then a :: pattern a b k 0 n
    else b :: pattern a b k (r+1) n

def shape (a b : α) (i r : Nat) : List (Entry α) :=
  if r = 0 then [(i,a)] else [(i,a),(i+r,b)]

theorem onLow {a x : α} {i : Nat} (e : q.entries = [(i,a)]) (j : Nat) :
    let z := insert (j,x) q
    z.cost .test = 1 ∧
      z.value.entries = if a < x then [(i,a),(j,x)] else [(j,x)] := by
  have top : q.back = some (i,a) := by rw [q.back_eq,e]; rfl
  have tail : q.popBack.value.entries = [] := by rw [q.popBack_spec.1,e]; rfl
  have nil : q.popBack.value.back = none := by rw [Deque.back_eq,tail]; rfl
  have last : insert (j,x) q.popBack.value = .pure (q.popBack.value.push (j,x)) := by
    rw [insert,nil]
  rw [insert,top]
  by_cases small : a < x
  · simp [small,Deque.push_eq,e]
  · simp [small,last,Joint.pure,Deque.push_eq,tail]

theorem onPlateau {a b x : α} {i r : Nat} (e : q.entries = shape a b i r)
    (le : x ≤ b) (j : Nat) :
    let z := insert (j,x) q
    z.cost .test + (if r = 0 then 1 else 0) = 2 ∧
      z.value.entries = if a < x then [(i,a),(j,x)] else [(j,x)] := by
  by_cases first : r = 0
  · simp only [shape,ite_eq_left first] at e
    obtain ⟨c,v⟩ := onLow (x := x) e j
    exact ⟨by simp [c,first],v⟩
  simp only [shape,ite_eq_right first] at e
  have top : q.back = some (i+r,b) := by rw [q.back_eq,e]; rfl
  have rem : q.popBack.value.entries = [(i,a)] := by rw [q.popBack_spec.1,e]; rfl
  obtain ⟨c,v⟩ := onLow (x := x) rem j
  rw [insert,top]
  simp [not_lt.mpr le,c,v,first]

def offset (k r : Nat) := if r = 0 then k-1 else r-1

theorem offsets (n k r : Nat) (hk : 0 < k) :
    (n+1+offset k r)/k = (n+r)/k + if r = 0 then 1 else 0 := by
  by_cases e : r = 0
  · simp only [offset,e,ite_true,Nat.add_zero,show n+1+(k-1) = n+k by omega]
    exact Nat.add_div_right n hk
  · simp only [offset,ite_eq_right e,Nat.add_zero,show n+1+(r-1) = n+r by omega]

omit [LinearOrder α] in
theorem no_expiry (lo need : Nat) {p : Entry α} {s : List (Entry α)}
    (eq : q.entries = p::s) (live : need = 0 → lo < p.1) :
    advance lo need q = q := by
  unfold advance
  split
  · next e =>
    have ne := Nat.ne_of_gt (live e)
    simp [expire,Deque.front_eq,eq,ne,Measured.pure]
  · rfl

/-- The lag `r` is the distance from the latest low key. Exactly the
arrivals immediately following a low key use one comparison instead of two. -/
theorem pattern_cost {a b : α} (lt : a < b) (k n : Nat) (i r need : Nat)
    (small : r < k) (fits : i+r+1+need = lo+k) (eq : q.entries = shape a b i r) :
    (run lo (i+r+1) need q (pattern a b k r n)).cost .test + (n+offset k r)/k = 2*n := by
  induction n generalizing lo i r need q with
  | zero =>
    have less : offset k r < k := by unfold offset; split <;> omega
    simp [pattern,run,Joint.pure,Nat.div_eq_of_lt less]
  | succ n ih =>
    have hk : 0 < k := by omega
    rw [offsets n k r hk,pattern]
    by_cases close : r+1 = k
    · rw [ite_eq_left close,run_step]
      let z := insert (i+r+1,a) q
      obtain ⟨c,v⟩ := onPlateau eq lt.le (i+r+1)
      have singleton : z.value.entries = [(i+r+1,a)] := v.trans (ite_eq_right (lt_irrefl _))
      have same := no_expiry lo need singleton (by simp; omega)
      have step := ih (lo := shift lo need) (i+r+1) 0 (need-1) hk
        (by unfold shift; split <;> omega) (show z.value.entries = shape a b (i+r+1) 0 by
          simpa [shape] using singleton)
      rw [show offset k 0 = r by simp [offset]; omega,Nat.add_zero (i+r+1)] at step
      unfold z at same step
      rw [same]
      omega
    · rw [ite_eq_right close,run_step]
      let z := insert (i+r+1,b) q
      obtain ⟨c,v⟩ := onPlateau eq (le_refl b) (i+r+1)
      have pair : z.value.entries = [(i,a),(i+r+1,b)] := v.trans (ite_eq_left lt)
      have same := no_expiry lo need pair (by simp; omega)
      have step := ih (lo := shift lo need) i (r+1) (need-1) (by omega)
        (by unfold shift; split <;> omega) (show z.value.entries = shape a b i (r+1) by
          simpa [shape,Nat.add_assoc] using pair)
      rw [show offset k (r+1) = r by simp [offset],← Nat.add_assoc i r] at step
      unfold z at same step
      rw [same]
      omega

omit [LinearOrder α] in
theorem pattern_length (a b : α) (k r n : Nat) :
    (pattern a b k r n).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [pattern]; split <;> simp [ih]

/-- At every length and width, two distinct keys suffice to attain the bound. -/
theorem sharp {a b : α} (lt : a < b) (width n : Nat) :
    ∃ xs : List α, xs.length = n ∧ (minima width xs).cost .test = limit width n := by
  match width, n with
  | 0,n => exact ⟨List.replicate n a, by simp,rfl⟩
  | 1,n => exact ⟨List.replicate n a, by simp,singleton _ _⟩
  | k+2,0 => exact ⟨[],rfl,by simp [minima,run,Joint.pure,limit]⟩
  | k+2,n+1 =>
    refine ⟨a :: pattern a b (k+1) 0 n, by simp [pattern_length], ?_⟩
    let q := Deque.empty.push (0,a)
    have one : insert (0,a) .empty = .pure q := by rw [insert]; rfl
    have h := pattern_cost lt (k+1) n 0 0 k (lo := 0) (q := q) (by omega) (by omega) rfl
    rw [minima,run_step,one]
    change 0 + (run 0 1 k q (pattern a b (k+1) 0 n)).cost .test = limit _ _
    simp [limit]
    simp only [Nat.zero_add,offset,ite_true,Nat.add_sub_cancel] at h
    omega

theorem max_bound (width : Nat) (xs : List α) :
    (maxima width xs).cost .test ≤ limit width xs.length :=
  bound (α := αᵒᵈ) width xs

theorem max_sharp {a b : α} (lt : a < b) (width n : Nat) :
    ∃ xs : List α, xs.length = n ∧ (maxima width xs).cost .test = limit width n :=
  sharp (α := αᵒᵈ) (a := b) (b := a) lt width n

end AlgorithmAnalysis.MonotoneWindow
