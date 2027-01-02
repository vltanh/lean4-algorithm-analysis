module
public import AlgorithmAnalysis.DataStructures.FenwickOrder

/-!
# Removing live positions by rank

A Fenwick tree stores multiplicities on the key universe `[0,n)`. Its logical
contents form a sorted list, which may contain repetitions. A descent selects
an occurrence by zero-based rank. Decrementing its cell deletes exactly that
occurrence. The same descent selects the last key below a cutoff.

The cost counts logical cell reads and writes. Initialization is separate.
-/

@[expose] public section
namespace AlgorithmAnalysis.LiveRanks
open Fenwick Measured Finset

inductive Access | cell

def below (xs : List ℕ) (j : ℕ) := xs.countP (· < j)

theorem below_succ (xs : List ℕ) (j : ℕ) :
    below xs (j+1) = below xs j + xs.count j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [below, List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq] at *
    split_ifs <;> omega

theorem histogram (xs : List ℕ) (j : ℕ) :
    (∑ i ∈ range j, (xs.count i : ℤ)) = below xs j := by
  induction j with
  | zero => simp [below]
  | succ j ih => rw [sum_range_succ, ih, below_succ]; omega

theorem below_all {xs : List ℕ} {n : ℕ} (bounded : ∀ a ∈ xs, a < n) :
    below xs n = xs.length :=
  List.countP_eq_length.mpr (fun a ha => decide_eq_true (bounded a ha))

theorem below_iff {xs : List ℕ} (sorted : xs.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < xs.length) (j : ℕ) : below xs j ≤ i ↔ j ≤ xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have small (h : j ≤ a) : below xs j = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      simp [h.trans (first x hx)]
    have step : below (a::xs) j = below xs j + if a < j then 1 else 0 := by
      simp [below, List.countP_cons]
    rw [step]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      split
      · omega
      · rw [small (by omega)]; omega
    | succ i =>
      simp only [List.getElem_cons_succ]
      have h : i < xs.length := by simpa using hi
      split
      · simpa using ih rest h
      · have := first _ (List.getElem_mem h)
        rw [small (by omega)]; omega

structure Holds (t : Tree) (n : ℕ) (xs : List ℕ) : Prop where
  rep : Represents t n (fun j => xs.count j)
  bounded : ∀ a ∈ xs, a < n

variable {t : Tree} {n : ℕ} {xs : List ℕ}

theorem Holds.insert (ok : Holds t n xs) {x : ℕ} (hx : x < n) :
    Holds (Fenwick.add t x 1).value n (x::xs) ∧
    (Fenwick.add t x 1).cost ≤ bits n := by
  obtain ⟨v,c,_⟩ := ok.rep.add_spec x 1
  refine ⟨⟨v.congr ?_, List.forall_mem_cons.mpr ⟨hx,ok.bounded⟩⟩, c⟩
  intro j _
  simp only [RangeSums.bump,List.count_cons,beq_iff_eq]
  split <;> simp

theorem Holds.erase (ok : Holds t n xs) {x : ℕ} (hx : x ∈ xs) :
    Holds (Fenwick.add t x (-1)).value n (xs.erase x) ∧
    (Fenwick.add t x (-1)).cost ≤ bits n := by
  obtain ⟨v,c,_⟩ := ok.rep.add_spec x (-1)
  refine ⟨⟨v.congr ?_,fun _ h => ok.bounded _ (List.erase_sublist.subset h)⟩, c⟩
  intro j _
  simp only [RangeSums.bump,List.count_erase,beq_iff_eq]
  have := List.count_pos_iff.mpr hx
  split
  · subst j
    omega
  · simp

theorem Holds.perm (ok : Holds t n xs) {ys : List ℕ} (p : xs.Perm ys) : Holds t n ys :=
  ⟨ok.rep.congr (fun j _ => by rw [p.count_eq]), fun a h => ok.bounded a (p.mem_iff.mpr h)⟩

def inventory (n : ℕ) : List ℕ → Measured Write Tree
  | [] => .pure (buildFrom n (fun _ => 0)).value
  | x::l => (inventory n l).bind fun s => Fenwick.add s x 1

theorem inventory_spec (bound : ∀ a ∈ xs, a < n) :
    Holds (inventory n xs).value n xs ∧ (inventory n xs).cost ≤ xs.length * bits n := by
  induction xs with
  | nil =>
    refine ⟨⟨(buildFrom_spec n (fun _ => 0)).1.congr ?_, bound⟩, Nat.zero_le _⟩
    simp
  | cons a xs ih =>
    obtain ⟨h,b⟩ := List.forall_mem_cons.mp bound
    obtain ⟨v,c⟩ := ih b
    obtain ⟨u,d⟩ := v.insert h
    exact ⟨u, by rw [List.length_cons,Nat.succ_mul]; exact Nat.add_le_add c d⟩

def full (n : ℕ) := buildFrom n (fun _ => 1)

theorem full_spec (n : ℕ) :
    Holds (full n).value n (List.range n) ∧ (full n).cost + RankCarry.pop n = n := by
  obtain ⟨v,c⟩ := buildFrom_spec n (fun _ => 1)
  refine ⟨⟨v.congr ?_,fun _ h => List.mem_range.mp h⟩,c⟩
  intro i hi
  simp [List.count_range,hi]

theorem Holds.rank (ok : Holds t n xs) (i : ℕ) :
    let z := select ((i : ℤ)+1) t
    z.value.1 ≤ n ∧ (∀ j ≤ n, below xs j ≤ i ↔ j ≤ z.value.1) ∧ z.cost ≤ bits n := by
  obtain ⟨v,h,c⟩ := ok.rep.select_spec (by intros; simp) (show 0 < (i : ℤ)+1 by omega)
  refine ⟨v,fun j hj => ?_,c⟩
  have := h j hj
  rw [histogram] at this
  omega

theorem Holds.lookup (ok : Holds t n xs) (sorted : xs.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < xs.length) : (select ((i : ℤ)+1) t).value.1 = xs[i] := by
  obtain ⟨h,v,_⟩ := ok.rank i
  exact le_antisymm ((below_iff sorted hi _).mp ((v _ h).mpr le_rfl))
    ((v _ (ok.bounded _ (List.getElem_mem hi)).le).mp ((below_iff sorted hi _).mpr le_rfl))

/-- Return `none` for an out-of-range rank, leaving the tree unchanged. -/
def remove (n : ℕ) (t : Tree) (i : ℕ) : Measured Access (Option ℕ × Tree) :=
  let z := select ((i : ℤ)+1) t
  let j := z.value.1
  if j < n then
    let u := Fenwick.add t j (-1)
    ⟨(some j,u.value),z.cost+u.cost⟩
  else ⟨(none,t),z.cost⟩

theorem split_rank {i : ℕ} (hi : i < xs.length) : xs.Perm (xs[i]::xs.eraseIdx i) := by
  have h := List.take_append_drop i xs
  rw [List.drop_eq_getElem_cons hi] at h
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [← h]
  exact List.perm_middle

theorem Holds.remove_spec (ok : Holds t n xs) (sorted : xs.Pairwise (· ≤ ·)) (i : ℕ) :
    let z := remove n t i
    z.value.1 = xs[i]? ∧ Holds z.value.2 n (xs.eraseIdx i) ∧ z.cost ≤ 2*bits n := by
  obtain ⟨_,v,c⟩ := ok.rank i
  unfold remove
  dsimp only
  by_cases h : i < xs.length
  · have inlist := List.getElem_mem h
    have lt := ok.bounded _ inlist
    have u := (ok.perm (split_rank h)).erase List.mem_cons_self
    simp only [List.erase_cons_head] at u
    rw [ok.lookup sorted h, ite_eq_left lt, List.getElem?_eq_getElem h]
    exact ⟨rfl,u.1,by dsimp only; have := u.2; omega⟩
  · have le := (v n le_rfl).mp (by rw [below_all ok.bounded]; omega)
    rw [ite_eq_right (not_lt_of_ge le),List.getElem?_eq_none (by omega),List.eraseIdx_of_length_le (by omega)]
    exact ⟨rfl,ok,by dsimp only; omega⟩


/-- Sell a highest-priced item with price at most the bid. The input
multiset can have arbitrary multiplicities. -/
def sell (n : ℕ) (t : Tree) (bid : ℕ) : Measured Access (Option ℕ × Tree) :=
  let k := prefixSum t (min n (bid+1))
  if 0 < k.value then
    let z := select k.value t
    let u := Fenwick.add t z.value.1 (-1)
    ⟨(some z.value.1,u.value),k.cost + z.cost + u.cost⟩
  else ⟨(none,t),k.cost⟩

def Sale (n : ℕ) (xs : List ℕ) (bid : ℕ) (result : Option ℕ × Tree) : Prop :=
  match result.1 with
  | none => (∀ a ∈ xs, bid < a) ∧ Holds result.2 n xs
  | some p => p ∈ xs ∧ p ≤ bid ∧ (∀ a ∈ xs, a ≤ bid → a ≤ p) ∧ Holds result.2 n (xs.erase p)

theorem Holds.sell_spec (ok : Holds t n xs) (bid : ℕ) :
    (sell n t bid).Ensures (RankCarry.pop (min n (bid+1)) + 2 * bits n) (Sale n xs bid) := by
  let j := min n (bid+1)
  have le : j ≤ n := min_le_left _ _
  obtain ⟨eq,c,_⟩ := ok.rep.prefix_spec le
  rw [histogram] at eq
  unfold sell
  dsimp only
  split
  next pos =>
    let k := (prefixSum t j).value
    change 0 < (prefixSum t j).value at pos
    let p := (select k t).value.1
    obtain ⟨bound,v,cost⟩ := ok.rep.select_spec (by intros; simp) pos
    have lt : p < j := by
      have h := v j le
      rw [histogram] at h
      unfold p k
      omega
    have top (i : ℕ) (hi : i ≤ n) : (below xs i : ℤ) < k ↔ i ≤ p := by
      simpa only [histogram] using v i hi
    have h := (top p bound).mpr le_rfl
    have hh := mt (top (p+1) (by omega)).mp (show ¬ p+1 ≤ p by omega)
    rw [below_succ] at hh
    have mem : p ∈ xs := List.count_pos_iff.mp (by omega)
    obtain ⟨rep,b⟩ := ok.erase mem
    refine ⟨by dsimp only; unfold p k at b; unfold j at b c cost; omega,
      mem,show p ≤ bid by unfold j at lt; omega,?_,rep⟩
    intro a ha hb
    have an := ok.bounded a ha
    have al : a < j := lt_min an (by omega)
    by_contra! hp
    have mass : 0 < xs.count a := List.count_pos_iff.mpr ha
    have strict : below xs a < below xs j := by
      have mono : ∀ m, a+1 ≤ m → below xs (a+1) ≤ below xs m := by
        intro m hm
        induction hm with
        | refl => exact le_rfl
        | @step r _ ih => rw [below_succ xs r]; omega
      have w := mono j al
      rw [below_succ] at w
      omega
    exact (not_le_of_gt hp) ((top a an.le).mp (by unfold k; omega))
  next hz =>
    change ¬ 0 < (prefixSum t j).value at hz
    refine ⟨by dsimp only; unfold j at c; omega,?_,ok⟩
    intro a ha
    by_contra! small
    have counted : 0 < below xs j := List.countP_pos_iff.mpr
      ⟨a,ha,decide_eq_true (lt_min (ok.bounded _ ha) (by omega))⟩
    omega

/-- Interpret requests as zero-based positions in the current list. -/
def listRemovals (xs : List ℕ) : List ℕ → List (Option ℕ)
  | [] => []
  | i::is => xs[i]? :: listRemovals (xs.eraseIdx i) is

def removals (n : ℕ) (t : Tree) : List ℕ → Measured Access (List (Option ℕ))
  | [] => .pure []
  | i::is => (remove n t i).bind fun z => (removals n z.2 is).map (z.1 :: ·)

theorem Holds.removals_spec (ok : Holds t n xs) (sorted : xs.Pairwise (· ≤ ·)) (is : List ℕ) :
    (removals n t is).Ensures (is.length * (2 * bits n)) (· = listRemovals xs is) := by
  induction is generalizing t xs with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons i is ih =>
    obtain ⟨val,v,c⟩ := ok.remove_spec sorted i
    obtain ⟨b,w⟩ := ih v (sorted.sublist (List.eraseIdx_sublist _ _))
    refine ⟨by rw [List.length_cons,Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add c b,?_⟩
    simp only [removals,Measured.bind,Measured.map,val,w,listRemovals]

/-- The next skip starts at the successor of the removed position.
The cursor is interpreted cyclically, including deletion at the end. -/
def circle (skip : ℕ) (cursor : ℕ) (xs : List ℕ) : List ℕ :=
  if h : 0 < xs.length then
    let i := (cursor+skip) % xs.length
    xs[i]'(Nat.mod_lt _ h) :: circle skip i (xs.eraseIdx i)
  else []
termination_by xs.length
decreasing_by
  rw [List.length_eraseIdx,ite_eq_left (Nat.mod_lt _ h)]
  omega

def rounds (n skip : ℕ) : ℕ → ℕ → Tree → Measured Access (List ℕ)
  | 0,_,_ => .pure []
  | m+1,cursor,t =>
    let i := (cursor+skip) % (m+1)
    (remove n t i).bind fun z => (rounds n skip m i z.2).map (z.1.getD n :: ·)

theorem Holds.rounds_spec (ok : Holds t n xs) (sorted : xs.Pairwise (· ≤ ·))
    (skip cursor m : ℕ) (hm : xs.length = m) :
    let z := rounds n skip m cursor t
    z.value = circle skip cursor xs ∧ z.value.Perm xs ∧ z.cost ≤ m * (2 * bits n) := by
  induction m generalizing t xs cursor with
  | zero =>
    have e := List.length_eq_zero_iff.mp hm
    subst xs
    rw [rounds,circle]
    simp [Measured.pure]
  | succ m ih =>
    let i := (cursor+skip) % (m+1)
    have hi : i < xs.length := by rw [hm]; exact Nat.mod_lt _ (Nat.succ_pos _)
    obtain ⟨val,v,c⟩ := ok.remove_spec sorted i
    rw [List.getElem?_eq_getElem hi] at val
    obtain ⟨eq,p,b⟩ := ih v (sorted.sublist (List.eraseIdx_sublist _ _)) i
      (by rw [List.length_eraseIdx,ite_eq_left hi,hm,Nat.add_sub_cancel])
    have h : 0 < xs.length := by omega
    rw [rounds,circle, dite_eq_left h]
    simp only [Measured.bind,Measured.map,show (cursor+skip) % xs.length = i by rw [hm]]
    rw [val,Option.getD_some]
    exact ⟨congrArg (xs[i] :: ·) eq, (p.cons _).trans (split_rank hi).symm,
      by rw [Nat.succ_mul,Nat.add_comm (m * _)]; exact Nat.add_le_add c b⟩

def josephus (n skip : ℕ) := rounds n skip n 0 (full n).value

theorem josephus_spec (n skip : ℕ) :
    let z := josephus n skip
    z.value = circle skip 0 (List.range n) ∧ z.value.Perm (List.range n) ∧
    z.cost ≤ n * (2 * bits n) :=
  (full_spec n).1.rounds_spec List.pairwise_le_range skip 0 n List.length_range

end AlgorithmAnalysis.LiveRanks
