module
public import AlgorithmAnalysis.Sequences.CountJoin
public import AlgorithmAnalysis.Sequences.Prefixes
public import Std.Data.HashMap.Lemmas

/-!
# Counting intervals by prefix difference

Signed data use a hash table of later prefixes. With strictly positive
entries, the prefixes are already sorted and the same count is a merge
join. The two cursors exclude the final start and the empty end.
-/

@[expose] public section
namespace AlgorithmAnalysis.PrefixCounts
open Measured Prefixes CountJoin

abbrev Table := Std.HashMap ℤ ℕ

def bump (m : Table) (x : ℤ) := m.alter x fun a => some (a.getD 0 + 1)

theorem bump_spec (m : Table) (x y : ℤ) :
    (bump m x)[y]?.getD 0 = m[y]?.getD 0 + if x = y then 1 else 0 := by
  by_cases e : x = y <;> simp [bump,Std.HashMap.getElem?_alter,e]

def scan (g s : ℤ) : List ℤ → Measured Dictionary (Table × ℕ)
  | [] => tick Dictionary (bump ∅ s,0)
  | x::xs =>
    (scan g (s+x) xs).bind fun z =>
    (tick Dictionary (z.1[s+g]?.getD 0)).bind fun c =>
    tick Dictionary (bump z.1 s,z.2+c)

theorem scan_spec (g s : ℤ) (xs : List ℤ) :
    let z := scan g s xs
    (∀ y, z.value.1[y]?.getD 0 = (starts s xs).count y) ∧
      z.value.2 = Prefixes.all g xs ∧ z.cost = 2*xs.length+1 := by
  induction xs generalizing s with
  | nil => simp [scan,tick,bump_spec,starts,List.count_cons,Prefixes.all]
  | cons x xs ih =>
    obtain ⟨m,w,c⟩ := ih (s+x)
    simp only [scan,Measured.bind,tick,bump_spec,m,w,c,List.length_cons,Prefixes.all,shifted]
    exact ⟨fun y => by simp [starts,List.count_cons],trivial,by omega⟩

def hashed (g : ℤ) (xs : List ℤ) := (scan g 0 xs).map Prod.snd

theorem hashed_spec (g : ℤ) (xs : List ℤ) :
    (hashed g xs).value = Prefixes.all g xs ∧ (hashed g xs).cost = 2*xs.length+1 :=
  (scan_spec g 0 xs).2

theorem hashed_eq (g : ℤ) (xs : List ℤ) : hashed g xs = countSum g xs := by
  obtain ⟨v,c⟩ := hashed_spec g xs
  obtain ⟨u,d⟩ := countSum_spec g xs
  exact congrArg₂ Measured.mk (v.trans u.symm) (c.trans d.symm)

def Positive (xs : List ℤ) := ∀ x ∈ xs, 0 < x

variable {xs : List ℤ} {x : ℤ}

theorem Positive.tail (p : Positive (x::xs)) : Positive xs := fun y m => p y (.tail _ m)

theorem Positive.first (p : Positive (x::xs)) : 0 < x := p x (.head _)

theorem starts_length (s : ℤ) (xs : List ℤ) : (starts s xs).length = xs.length+1 := by
  induction xs generalizing s <;> simp_all [starts]

theorem starts_ne (s : ℤ) (xs : List ℤ) : starts s xs ≠ [] := by
  intro e
  have := starts_length s xs
  rw [e,List.length_nil] at this
  omega

theorem Positive.minimum (p : Positive xs) (s : ℤ) : ∀ y ∈ starts s xs, s ≤ y := by
  induction xs generalizing s with
  | nil => simp [starts]
  | cons x xs ih =>
    rw [starts]
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    · have := ih p.tail (s+x) y m
      have := p.first
      omega

theorem Positive.strict (p : Positive xs) (s : ℤ) : (starts s xs).Pairwise (· < ·) := by
  induction xs generalizing s with
  | nil => simp [starts]
  | cons x xs ih =>
    rw [starts,List.pairwise_cons]
    refine ⟨fun y m => ?_,ih p.tail (s+x)⟩
    have := p.tail.minimum (s+x) y m
    have := p.first
    omega

theorem Positive.no_initial (p : Positive xs) {g : ℤ} (le : g ≤ 0) :
    initial g xs = 0 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    have := p.first
    rw [initial,ih p.tail (by omega),ite_eq_right (by omega)]

theorem Positive.no_hits (p : Positive xs) {g : ℤ} (le : g ≤ 0) :
    Prefixes.all g xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Prefixes.all,ih p.tail,p.no_initial le]

def targets (g : ℤ) (prefixes : List ℤ) := prefixes.dropLast.map (· + g)

private theorem skip_first (s g : ℤ) (p : Positive xs) (pos : 0 < g) :
    ((targets g (starts s xs)).map (fun k => (starts s xs).count k)) =
    ((targets g (starts s xs)).map (fun k => (starts s xs).tail.count k)) := by
  apply List.map_congr_left
  intro k m
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  have := p.minimum s y ((List.dropLast_subset _) hy)
  have ne : s ≠ y + g := by omega
  cases xs <;> simp [starts,ne]

theorem overlap_sum (s g : ℤ) (p : Positive xs) (pos : 0 < g) :
    overlap (units (targets g (starts s xs))) (units (starts s xs).tail) =
      Prefixes.all g xs := by
  rw [overlap_units]
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [starts,targets,List.dropLast_cons_of_ne_nil (starts_ne _ _),List.map_cons,
      List.map_cons,List.sum_cons,List.tail_cons,shifted,Prefixes.all,Nat.add_comm]
    change (((targets g (starts (s+x) xs)).map _).sum + _) = _
    rw [skip_first _ _ p.tail pos, ih (s+x) p.tail]

def twoPointers (g : ℤ) (xs : List ℤ) : Measured Probe ℕ :=
  if g ≤ 0 then .pure 0
  else
    let p := starts 0 xs
    join (units (targets g p)) (units p.tail)

theorem twoPointers_spec (g : ℤ) (p : Positive xs) :
    (twoPointers g xs).Ensures (2*xs.length-1) (· = Prefixes.all g xs) := by
  rw [twoPointers]
  split
  next le => exact ⟨Nat.zero_le _,(p.no_hits le).symm⟩
  next ng =>
    have a := (p.strict 0).sublist (List.dropLast_sublist _)
    have b := (p.strict 0).sublist (List.tail_sublist _)
    have o : Ordered (units (targets g (starts 0 xs))) :=
      ordered_units (List.pairwise_map.mpr (a.imp fun h => Int.add_lt_add_right h g))
    obtain ⟨c,e⟩ := join_spec o (ordered_units b)
    refine ⟨?_,e.trans (overlap_sum 0 g p (by omega))⟩
    simpa only [units,targets,List.length_map,List.length_dropLast,List.length_tail,
      starts_length,Nat.add_sub_cancel,Nat.two_mul] using c

theorem agree (g : ℤ) (p : Positive xs) :
    (twoPointers g xs).value = (hashed g xs).value :=
  (twoPointers_spec g p).2.trans (hashed_spec g xs).1.symm


private theorem evens (s : ℤ) (n : ℕ) :
    let p := starts s (List.replicate n 2)
    units (targets 1 p) = grid (s+1) 2 n ∧ units p.tail = grid (s+2) 2 n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨left,right⟩ := ih (s+2)
    simp only [List.replicate_succ,starts,List.tail_cons]
    constructor
    · rw [targets,List.dropLast_cons_of_ne_nil (starts_ne _ _),List.map_cons,grid]
      change (s+1,1)::units (targets 1 (starts (s+2) (List.replicate n 2))) = _
      rw [left,show s+2+1=s+1+2 by omega]
    · rw [grid,← right]
      cases n <;> rfl

theorem twoPointers_sharp (n : ℕ) :
    Positive (List.replicate n 2) ∧ (twoPointers 1 (List.replicate n 2)).cost = 2*n-1 := by
  refine ⟨fun x m => by rw [(List.mem_replicate.mp m).2]; decide,?_⟩
  obtain ⟨left,right⟩ := evens 0 n
  have hit : join (grid (0+1) 2 n) (grid (0+2) 2 n) = ⟨0,2*n-1⟩ :=
    join_interleaved 1 1 (by decide) n
  simp only [twoPointers,ite_eq_right (by decide : ¬(1:ℤ) ≤ 0),left,right,hit]

end AlgorithmAnalysis.PrefixCounts
