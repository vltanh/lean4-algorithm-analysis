module
public import AlgorithmAnalysis.DataStructures.SegmentTree
public import Mathlib.Data.Finset.Card

/-!
# Summaries for range minimum updates

`next` is the successor of the largest value strictly below the peak, or zero
on a constant interval. A cap at least `next` can affect only the peak, whose
multiplicity and total contribution are known. A smaller cap merges distinct
values, giving the potential decrease used to pay for recursive updates.
-/

@[expose] public section
namespace AlgorithmAnalysis.Beats

structure Stats where
  peak : ℕ
  next : ℕ
  times : ℕ
  total : ℕ

structure Accurate (s : Stats) (xs : List ℕ) : Prop where
  mem : s.peak ∈ xs
  bound : ∀ y ∈ xs, y ≤ s.peak
  second : ∀ y ∈ xs, y < s.peak → y < s.next
  witness : s.next = 0 ∨ ∃ y ∈ xs, y < s.peak ∧ s.next = y + 1
  count : s.times = xs.count s.peak
  sum : s.total = xs.sum

variable {s t : Stats} {xs ys : List ℕ}

theorem Accurate.le (a : Accurate s xs) : s.next ≤ s.peak := by
  rcases a.witness with e | ⟨y,_,lt,e⟩ <;> omega

def single (x : ℕ) : Stats := ⟨x,0,1,x⟩

theorem accurate_single (x : ℕ) : Accurate (single x) [x] := by
  constructor <;> simp [single]

def equal (s t : Stats) : Stats :=
  ⟨s.peak, max s.next t.next, s.times + t.times, s.total + t.total⟩

def larger (s t : Stats) : Stats :=
  ⟨s.peak, max s.next (t.peak+1), s.times, s.total + t.total⟩

def combine (s t : Stats) : Stats :=
  if s.peak = t.peak then equal s t
  else if t.peak < s.peak then larger s t else larger t s

theorem Accurate.swap (a : Accurate s (xs ++ ys)) : Accurate s (ys ++ xs) := by
  have m : ∀ z, z ∈ ys ++ xs ↔ z ∈ xs ++ ys := by
    simp only [List.mem_append, or_comm]
    exact fun _ => trivial
  refine ⟨(m _).mpr a.mem, fun z hz => a.bound _ ((m _).mp hz),
    fun z hz => a.second _ ((m _).mp hz),?_,?_,?_⟩
  · simpa only [m] using a.witness
  · rw [a.count, List.count_append, List.count_append, Nat.add_comm]
  · rw [a.sum, List.sum_append, List.sum_append, Nat.add_comm]

theorem Accurate.equal (a : Accurate s xs) (b : Accurate t ys) (e : s.peak = t.peak) :
    Accurate (equal s t) (xs ++ ys) := by
  constructor <;> simp only [Beats.equal, List.mem_append, List.count_append, List.sum_append]
  · exact .inl a.mem
  · rintro y (hy|hy)
    · exact a.bound y hy
    · exact e.symm ▸ b.bound y hy
  · rintro y (hy|hy) lt
    · exact lt_of_lt_of_le (a.second y hy lt) (le_max_left _ _)
    · exact lt_of_lt_of_le (b.second y hy (by omega)) (le_max_right _ _)
  · rcases a.witness with h | ⟨x,hx,lt,eq⟩ <;>
      rcases b.witness with k | ⟨y,hy,lt',eq'⟩
    · left
      omega
    · exact .inr ⟨y,.inr hy,by omega,by omega⟩
    · exact .inr ⟨x,.inl hx,lt,by omega⟩
    · by_cases h : s.next ≤ t.next
      · exact .inr ⟨y,.inr hy,by omega,by omega⟩
      · exact .inr ⟨x,.inl hx,lt,by omega⟩
  · rw [a.count, b.count, e]
  · rw [a.sum, b.sum]

theorem Accurate.larger (a : Accurate s xs) (b : Accurate t ys) (lt : t.peak < s.peak) :
    Accurate (larger s t) (xs ++ ys) := by
  constructor <;> simp only [Beats.larger, List.mem_append, List.count_append, List.sum_append]
  · exact .inl a.mem
  · rintro y (hy|hy)
    · exact a.bound y hy
    · exact (b.bound y hy).trans lt.le
  · rintro y (hy|hy) h
    · exact lt_of_lt_of_le (a.second y hy h) (le_max_left _ _)
    · have := b.bound y hy
      omega
  · right
    by_cases h : s.next ≤ t.peak+1
    · exact ⟨t.peak,.inr b.mem,lt,by omega⟩
    · rcases a.witness with e | ⟨y,hy,l,e⟩
      · omega
      · exact ⟨y,.inl hy,l,by omega⟩
  · have no : s.peak ∉ ys := fun m => lt.not_ge (b.bound _ m)
    rw [a.count, List.count_eq_zero_of_not_mem no, Nat.add_zero]
  · rw [a.sum, b.sum]

theorem Accurate.combine (a : Accurate s xs) (b : Accurate t ys) :
    Accurate (combine s t) (xs ++ ys) := by
  rw [Beats.combine]
  split
  · exact a.equal b ‹_›
  · split
    · exact a.larger b ‹_›
    · exact (b.larger a (by omega)).swap

def clip (c : ℕ) (xs : List ℕ) := xs.map (min c)

theorem clip_id (c : ℕ) (h : ∀ y ∈ xs, y ≤ c) : clip c xs = xs := by
  exact (List.map_congr_left (g := id) (fun y m => min_eq_right (h y m))).trans (List.map_id _)

theorem clip_clip {c p : ℕ} (h : c ≤ p) : clip c (clip p xs) = clip c xs := by
  simp [clip, List.map_map, Function.comp_def, ← min_assoc, min_eq_left h]

def lower (s : Stats) (c : ℕ) : Stats :=
  if s.peak ≤ c then s
  else ⟨c,s.next,s.times,s.total - (s.peak-c)*s.times⟩

private theorem clip_count_sum (c p : ℕ) (lt : c < p)
    (elig : ∀ y ∈ xs, y = p ∨ y < c) :
    (clip c xs).count c = xs.count p ∧
      xs.sum = (clip c xs).sum + (p-c) * xs.count p := by
  induction xs with
  | nil => simp [clip]
  | cons x xs ih =>
    obtain ⟨count,sum⟩ := ih fun y m => elig y (.tail _ m)
    change (min c x :: clip c xs).count c = _ ∧ _ = (min c x :: clip c xs).sum + _
    rcases elig x (.head _) with rfl | small
    · simp only [min_eq_left lt.le, List.count_cons, beq_self_eq_true, ↓reduceIte, count,
        List.sum_cons, Nat.mul_add, Nat.mul_one]
      refine ⟨trivial,?_⟩
      omega
    · have ne : x ≠ p := by omega
      simp only [min_eq_right small.le, List.count_cons, beq_iff_eq,
        ne, small.ne, ↓reduceIte, count, List.sum_cons, Nat.add_zero]
      refine ⟨trivial,?_⟩
      omega

theorem Accurate.lower (a : Accurate s xs) {c : ℕ} (ok : s.next ≤ c) :
    Accurate (lower s c) (clip c xs) := by
  rw [Beats.lower]
  split
  next le =>
    rw [clip_id c (fun y m => (a.bound _ m).trans le)]
    exact a
  next gt =>
    have both := clip_count_sum (xs := xs) c s.peak (by omega) (by
      intro y m
      have := a.bound y m
      by_cases h : y = s.peak
      · exact .inl h
      · exact .inr (lt_of_lt_of_le (a.second y m (by omega)) ok))
    constructor <;> simp only [clip, List.mem_map]
    · exact ⟨s.peak,a.mem,min_eq_left (by omega)⟩
    · rintro _ ⟨y,_,rfl⟩
      exact min_le_left _ _
    · rintro _ ⟨y,m,rfl⟩ small
      have h := a.second y m (by omega)
      omega
    · rcases a.witness with e | ⟨y,m,_,e⟩
      · exact .inl e
      · exact .inr ⟨y,⟨y,m,min_eq_right (by omega)⟩,by omega,e⟩
    · exact a.count.trans both.1.symm
    · rw [a.sum, a.count]
      exact Nat.sub_eq_of_eq_add both.2

theorem Accurate.drop (a : Accurate s xs) {c : ℕ} (h : c < s.next) :
    (clip c xs).toFinset.card < xs.toFinset.card := by
  rw [clip, List.toFinset_map]
  refine lt_of_le_of_ne Finset.card_image_le fun eq => ?_
  rcases a.witness with e | ⟨y,m,lt,e⟩
  · omega
  · have inj := Finset.card_image_iff.mp eq
    exact lt.ne (inj (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr a.mem) (by omega))

end AlgorithmAnalysis.Beats
