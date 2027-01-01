module
public import AlgorithmAnalysis.DynamicProgramming.Scheduling
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Interval partitioning by earliest start

A job occupies a half-open interval of positive duration. Each room stores
its latest booking at the head during the scan. Failure to reuse a room
exhibits an instant at which every room is occupied. The public schedule
lists each room's bookings in chronological order.
-/

@[expose] public section
namespace AlgorithmAnalysis.Rooms
open Measured
variable {α : Type} (start finish : α → ℕ)

abbrev Schedule (α : Type) := List (List α)
inductive Test where | available

def active (t : ℕ) (x : α) := decide (start x ≤ t ∧ t < finish x)
def depth (xs : List α) (t : ℕ) := (xs.filter (active start finish t)).length

def Valid (xs : List α) (rooms : Schedule α) :=
  rooms.flatten.Perm xs ∧ ∀ r ∈ rooms, Scheduling.Feasible start finish r

theorem room_bound {room : List α} (ok : Scheduling.Feasible start finish room) (t : ℕ) :
    depth start finish room t ≤ 1 := by
  induction room with
  | nil => simp [depth]
  | cons x room ih =>
    obtain ⟨early,rest⟩ := List.pairwise_cons.mp ok
    by_cases h : active start finish t x = true
    · have empty : room.filter (active start finish t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy bad
        have := early y hy
        simp [active] at h bad
        omega
      simp [depth, h, empty]
    simpa [depth, List.filter_cons, h] using ih rest

theorem depth_bound {xs : List α} {rooms : Schedule α} (ok : Valid start finish xs rooms)
    (t : ℕ) : depth start finish xs t ≤ rooms.length := by
  obtain ⟨perm,good⟩ := ok
  unfold depth
  rw [← (perm.filter (active start finish t)).length_eq]
  clear perm
  induction rooms with
  | nil => simp
  | cons room rooms ih =>
    simp only [List.forall_mem_cons] at good
    have one := room_bound start finish good.1 t
    specialize ih good.2
    simp only [depth] at one
    simp only [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    omega

/-- Search the rooms in creation order. A touching endpoint is available. -/
def place (x : α) : Schedule α → Measured Test (Schedule α)
  | [] => Measured.pure [[x]]
  | [] :: rooms => Measured.pure ([x] :: rooms)
  | (y :: ys) :: rooms => (pay Test 1).bind fun _ =>
    if finish y ≤ start x then Measured.pure ((x :: y :: ys) :: rooms)
    else (place x rooms).map ((y :: ys) :: ·)

def Backwards (rooms : Schedule α) :=
  ∀ r ∈ rooms, r.Pairwise (fun later earlier => finish earlier ≤ start later)

theorem place_spec (x : α) (rooms : Schedule α) (ordered : Backwards start finish rooms)
    (earlier : ∀ y ∈ rooms.flatten, start y ≤ start x) :
    let z := place start finish x rooms
    z.value.flatten.Perm (x :: rooms.flatten) ∧ Backwards start finish z.value ∧
    z.cost ≤ rooms.length ∧
    (z.value.length = rooms.length ∨
      (z.value.length = rooms.length + 1 ∧ rooms.length ≤ depth start finish rooms.flatten (start x))) := by
  induction rooms with
  | nil => simp [place, Measured.pure, Backwards]
  | cons room rooms ih =>
    simp only [Backwards, List.forall_mem_cons] at ordered
    cases room with
    | nil => simpa [place, Measured.pure, Backwards] using ordered.2
    | cons y ys =>
      simp only [List.flatten_cons, List.cons_append, List.forall_mem_cons,
        List.forall_mem_append] at earlier
      obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered.1
      by_cases free : finish y ≤ start x
      · have compat : (x :: y :: ys).Pairwise (fun a b => finish b ≤ start a) := by
          refine List.pairwise_cons.mpr ⟨?_,ordered.1⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact free
          · exact (before z hz).trans earlier.1
        simp only [place, Measured.bind, pay, ite_eq_left free, Measured.pure]
        exact ⟨.refl _, by simpa [Backwards, compat] using ordered.2, by simp, .inl rfl⟩
      · obtain ⟨p,good,c,more⟩ := ih ordered.2 earlier.2.2
        simp only [place, Measured.bind, pay, ite_eq_right free, Measured.map]
        refine ⟨(p.append_left (y :: ys)).trans List.perm_middle,
          by simpa [Backwards, ordered.1] using good, by simp; omega, ?_⟩
        rcases more with h | ⟨h,b⟩
        · exact .inl (congrArg Nat.succ h)
        right
        have act : active start finish (start x) y = true := by
          simp [active, earlier.1]; omega
        refine ⟨congrArg Nat.succ h,?_⟩
        simp [depth] at b
        simp [depth, act]
        omega

/-- Process the reverse of a list sorted by start time. -/
def allocate : List α → Measured Test (Schedule α)
  | [] => Measured.pure []
  | x :: xs => (allocate xs).bind (place start finish x)

theorem allocate_spec (xs : List α) (pos : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise (fun x y => start y ≤ start x)) :
    let z := allocate start finish xs
    z.value.flatten.Perm xs ∧ Backwards start finish z.value ∧ z.value.length ≤ xs.length ∧
    (∃ t, z.value.length ≤ depth start finish xs t) ∧ z.cost ≤ xs.length.choose 2 := by
  induction xs with
  | nil => exact ⟨.refl _, by simp [Backwards, allocate, Measured.pure], le_rfl,
      ⟨0,le_rfl⟩, le_rfl⟩
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨p,ordered,small,⟨t,w⟩,cost⟩ := ih (fun y h => pos y (by simp [h])) rest
    obtain ⟨perm,valid,c,more⟩ :=
      place_spec start finish x _ ordered (fun y h => first y (p.subset h))
    simp only [allocate, Measured.bind, List.length_cons]
    refine ⟨perm.trans (p.cons _), valid, ?_, ?_, ?_⟩
    · rcases more with h | ⟨h,_⟩ <;> omega
    · rcases more with h | ⟨h,b⟩
      · refine ⟨t,?_⟩
        rw [h]
        simp only [depth, List.filter_cons] at w ⊢
        split
        · rw [List.length_cons]; omega
        · exact w
      · refine ⟨start x,?_⟩
        have busy : active start finish (start x) x = true :=
          decide_eq_true ⟨le_rfl, pos x (by simp)⟩
        unfold depth at b ⊢
        rw [(p.filter _).length_eq] at b
        rw [List.filter_cons, ite_eq_left busy, List.length_cons, h]
        omega
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm xs.length]
      exact Nat.add_le_add cost (c.trans small)

def partition (xs : List α) : Measured Test (Schedule α) :=
  (allocate start finish xs.reverse).map fun rooms => rooms.map List.reverse

def Optimal (xs : List α) (rooms : Schedule α) :=
  Valid start finish xs rooms ∧
  (∃ t, depth start finish xs t = rooms.length) ∧
  ∀ other, Valid start finish xs other → rooms.length ≤ other.length

theorem partition_spec (xs : List α) (pos : ∀ x ∈ xs, start x < finish x)
    (order : xs.Pairwise (fun x y => start x ≤ start y)) :
    (partition start finish xs).Ensures (xs.length.choose 2) (Optimal start finish xs) := by
  obtain ⟨perm,ok,_,⟨t,h⟩,bound⟩ := allocate_spec start finish xs.reverse
    (fun x hx => pos x (List.mem_reverse.mp hx)) (List.pairwise_reverse.mpr order)
  let rooms := (allocate start finish xs.reverse).value
  have valid : Valid start finish xs (rooms.map List.reverse) := by
    constructor
    · have rev := (List.reverse_perm rooms).flatten
      rw [List.flatten_reverse] at rev
      exact (List.reverse_perm _).symm.trans (rev.trans (perm.trans (List.reverse_perm xs)))
    intro room mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    exact List.pairwise_reverse.mpr (ok r hr)
  have cert : (rooms.map List.reverse).length ≤ depth start finish xs t := by
    rw [List.length_map]
    simpa [depth, rooms] using h
  rw [List.length_reverse] at bound
  exact ⟨bound,valid,⟨t,le_antisymm (depth_bound _ _ valid t) cert⟩,
    fun _ other => cert.trans (depth_bound _ _ other t)⟩

theorem repeated (x : α) (hx : start x < finish x) (n : ℕ) :
    (partition start finish (List.replicate n x)).cost = n.choose 2 := by
  have append (k : ℕ) : place start finish x (List.replicate k [x]) =
      ⟨List.replicate (k+1) [x], k⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      conv => lhs; arg 4; rw [List.replicate_succ]
      rw [place]
      simp [Measured.bind, pay, Measured.map, Nat.not_le_of_lt hx, ih,
        List.replicate_succ, Nat.add_comm 1 k]
  have alloc : allocate start finish (List.replicate n x) =
      ⟨List.replicate n [x], n.choose 2⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, allocate, ih, Measured.bind]
      simp only [append, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  simp [partition, alloc, Measured.map]

/-- Sort arbitrary input by start time. The charge covers room tests after sorting. -/
def schedule (xs : List α) : Measured Test (Schedule α) :=
  partition start finish (xs.mergeSort (fun x y => decide (start x ≤ start y)))

theorem schedule_spec (xs : List α) (pos : ∀ x ∈ xs, start x < finish x) :
    (schedule start finish xs).Ensures (xs.length.choose 2) (Optimal start finish xs) := by
  let le (x y : α) := decide (start x ≤ start y)
  have perm := List.mergeSort_perm xs le
  have order : (xs.mergeSort le).Pairwise (fun x y => start x ≤ start y) := by
    have o := List.pairwise_mergeSort (le := le)
      (by simp [le]; intros; omega) (by simp [le]; intros; omega) xs
    simpa [le] using o
  obtain ⟨c,⟨p,f⟩,⟨t,w⟩,opt⟩ := partition_spec start finish _
    (fun x hx => pos x (perm.subset hx)) order
  rw [perm.length_eq] at c
  unfold depth at w
  rw [(perm.filter _).length_eq] at w
  exact ⟨c,⟨p.trans perm, f⟩,⟨t,w⟩, fun rooms h => opt rooms ⟨h.1.trans perm.symm,h.2⟩⟩

end AlgorithmAnalysis.Rooms
