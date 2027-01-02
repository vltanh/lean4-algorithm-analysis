module
public import AlgorithmAnalysis.Sequences.SubsetSum

/-!
# Merging frequency lists

A row pairs a key with its multiplicity. Each list is strictly increasing
by key. Merging adds multiplicities at equal keys. Joining instead sums
products of matching multiplicities, counting pairs of positions.
-/

@[expose] public section
namespace AlgorithmAnalysis.CountJoin
open Measured

abbrev Row := ℤ × ℕ

inductive Probe | compare

def Ordered (xs : List Row) := xs.Pairwise fun p q => p.1 < q.1

def After (k : ℤ) (xs : List Row) := ∀ p ∈ xs, k < p.1

def eval (f : ℤ → ℕ) : List Row → ℕ
  | [] => 0
  | p::xs => p.2 * f p.1 + eval f xs

def mass (k : ℤ) := eval fun x => if x = k then 1 else 0

def merge : List Row → List Row → Measured Probe (List Row)
  | [],ys => .pure ys
  | xs,[] => .pure xs
  | p::xs,q::ys =>
    (tick Probe (compare p.1 q.1)).bind fun cmp =>
    match cmp with
    | .lt => (merge xs (q::ys)).map (p :: ·)
    | .gt => (merge (p::xs) ys).map (q :: ·)
    | .eq => (merge xs ys).map ((p.1,p.2+q.2) :: ·)
termination_by xs ys => xs.length + ys.length

def join : List Row → List Row → Measured Probe ℕ
  | [],_ | _,[] => .pure 0
  | p::xs,q::ys =>
    (tick Probe (compare p.1 q.1)).bind fun cmp =>
    match cmp with
    | .lt => join xs (q::ys)
    | .gt => join (p::xs) ys
    | .eq => (join xs ys).map (p.2 * q.2 + ·)
termination_by xs ys => xs.length + ys.length

variable {p q : Row} {xs ys : List Row} {k : ℤ}

theorem After.cons (h : After k xs) (lt : k < p.1) : After k (p::xs) := by
  rintro _ m
  rcases List.mem_cons.mp m with rfl | m
  · exact lt
  · exact h _ m

theorem Ordered.after (o : Ordered (p::xs)) : After p.1 xs :=
  (List.pairwise_cons.mp o).1

theorem Ordered.tail (o : Ordered (p::xs)) : Ordered xs := (List.pairwise_cons.mp o).2

theorem Ordered.above (o : Ordered (p::xs)) (lt : k < p.1) : After k (p::xs) :=
  After.cons (fun z m => lt.trans (o.after z m)) lt

theorem merge_after (a : After k xs) (b : After k ys) :
    After k (merge xs ys).value := by
  induction xs,ys using merge.induct with
  | case1 => rw [merge]; exact b
  | case2 l ne => rw [merge.eq_2 l ne]; exact a
  | case3 p xs q ys il ir ib =>
    have ax : After k xs := fun z m => a z (.tail _ m)
    have bys : After k ys := fun z m => b z (.tail _ m)
    rw [merge]
    simp only [Measured.bind,tick]
    split
    · exact (il ax b).cons (a p (.head _))
    · exact (ir a bys).cons (b q (.head _))
    · exact (ib ax bys).cons (a p (.head _))

structure Merged (xs ys : List Row) (z : Measured Probe (List Row)) : Prop where
  ordered : Ordered z.value
  size : z.value.length ≤ xs.length + ys.length
  cost : z.cost ≤ xs.length + ys.length - 1
  weights : ∀ f, eval f z.value = eval f xs + eval f ys

theorem merge_spec (a : Ordered xs) (b : Ordered ys) : Merged xs ys (merge xs ys) := by
  induction xs,ys using merge.induct with
  | case1 => rw [merge]; exact ⟨b,by simp [Measured.pure],Nat.zero_le _,by simp [eval,Measured.pure]⟩
  | case2 l ne =>
    rw [merge.eq_2 l ne]
    exact ⟨a,by simp [Measured.pure],Nat.zero_le _,by simp [eval,Measured.pure]⟩
  | case3 p xs q ys il ir ib =>
    rw [merge]
    simp only [Measured.bind,tick]
    split
    next h =>
      have lt := compare_lt_iff_lt.mp h
      obtain ⟨o,n,c,w⟩ := il a.tail b
      refine ⟨List.pairwise_cons.mpr ⟨merge_after a.after (b.above lt),o⟩,?_,?_,?_⟩
      · simp only [Measured.map,List.length_cons] at n ⊢
        omega
      · simp only [Measured.map,List.length_cons] at c ⊢
        omega
      · simp [Measured.map,eval,w,Nat.add_assoc]
    next h =>
      have gt := compare_gt_iff_gt.mp h
      obtain ⟨o,n,c,w⟩ := ir a b.tail
      refine ⟨List.pairwise_cons.mpr ⟨merge_after (a.above gt) b.after,o⟩,?_,?_,?_⟩
      · simp only [Measured.map,List.length_cons] at n ⊢
        omega
      · simp only [Measured.map,List.length_cons] at c ⊢
        omega
      · intro f
        simp only [Measured.map,eval,w]
        omega
    next h =>
      have eq := compare_eq_iff_eq.mp h
      obtain ⟨o,n,c,w⟩ := ib a.tail b.tail
      have bound : After p.1 ys := eq.symm ▸ b.after
      refine ⟨List.pairwise_cons.mpr ⟨merge_after a.after bound,o⟩,?_,?_,?_⟩
      · simp only [Measured.map,List.length_cons]
        omega
      · simp only [Measured.map,List.length_cons]
        omega
      · intro f
        simp only [Measured.map,eval,w,Nat.add_mul,eq]
        omega

def overlap (xs ys : List Row) := eval (fun k => mass k ys) xs

theorem After.zero (a : After k xs) : mass k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne := (a x (.head _)).ne'
    have tail := ih (fun z m => a z (.tail _ m))
    simp only [mass] at tail ⊢
    simp [eval,ne,tail]

theorem overlap_cons (p : Row) (xs ys : List Row) :
    overlap (p::xs) ys = p.2 * mass p.1 ys + overlap xs ys := rfl

theorem overlap_skip (a : After q.1 xs) (ys : List Row) :
    overlap xs (q::ys) = overlap xs ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have ne := (a p (.head _)).ne
    rw [overlap_cons, overlap_cons p _ ys, ih (fun z m => a z (.tail _ m))]
    simp [mass,eval,ne]

theorem overlap_nil (xs : List Row) : overlap xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [overlap_cons,mass,eval,ih]

theorem join_spec (a : Ordered xs) (b : Ordered ys) :
    (join xs ys).Ensures (xs.length + ys.length - 1) (· = overlap xs ys) := by
  induction xs,ys using join.induct with
  | case1 => rw [join]; exact ⟨Nat.zero_le _,rfl⟩
  | case2 l ne => rw [join.eq_2 l ne]; exact ⟨Nat.zero_le _,(overlap_nil l).symm⟩
  | case3 p xs q ys il ir ib =>
    rw [join]
    simp only [Measured.Ensures,Measured.bind,tick,List.length_cons]
    split
    next h =>
      have lt := compare_lt_iff_lt.mp h
      obtain ⟨c,w⟩ := il a.tail b
      simp only [List.length_cons] at c
      refine ⟨by omega,?_⟩
      rw [overlap_cons, (b.above lt).zero]
      simp [w]
    next h =>
      have gt := compare_gt_iff_gt.mp h
      obtain ⟨c,w⟩ := ir a b.tail
      simp only [List.length_cons] at c
      exact ⟨by omega,w.trans (overlap_skip (a.above gt) _).symm⟩
    next h =>
      have eq := compare_eq_iff_eq.mp h
      obtain ⟨c,w⟩ := ib a.tail b.tail
      have ax : After q.1 xs := eq ▸ a.after
      have hit : mass q.1 (q::ys) = q.2 := by
        have m := b.after.zero
        simp only [mass] at m ⊢
        simp [eval,m]
      simp only [Measured.map]
      refine ⟨by omega,?_⟩
      rw [overlap_cons,eq,hit,overlap_skip ax,w]

def units (xs : List ℤ) : List Row := xs.map (fun k => (k,1))

theorem mass_units (k : ℤ) (xs : List ℤ) : mass k (units xs) = xs.count k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass,units] at ih ⊢
    simp [eval,ih,List.count_cons,Nat.add_comm]

theorem ordered_units {xs : List ℤ} (a : xs.Pairwise (· < ·)) : Ordered (units xs) :=
  List.pairwise_map.mpr a

theorem overlap_units (xs ys : List ℤ) :
    overlap (units xs) (units ys) = (xs.map (fun k => ys.count k)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change overlap ((x,1)::units xs) _ = _
    rw [overlap_cons,mass_units,ih]
    simp

/-- Unit weights at evenly spaced keys. -/
def grid (s d : ℤ) : ℕ → List Row
  | 0 => []
  | n+1 => (s,1) :: grid (s+d) d n

theorem merge_interleaved (s d : ℤ) (pos : 0 < d) (n : ℕ) :
    merge (grid s (d+d) n) (grid (s+d) (d+d) n) = ⟨grid s d (2*n),2*n-1⟩ := by
  induction n generalizing s with
  | zero => rw [grid,grid,merge]; rfl
  | succ n ih =>
    have lt := compare_lt_iff_lt.mpr (show s < s+d by omega)
    rw [grid,grid,merge]
    simp only [Measured.bind,tick,lt,Measured.map,Nat.mul_succ,
      show 2*n+2=2*n+1+1 by omega,grid]
    cases n with
    | zero => rw [grid,merge]; rfl
    | succ n =>
      have gt := compare_gt_iff_gt.mpr (show s+d < s+(d+d) by omega)
      rw [grid,merge]
      simp only [Measured.bind,tick,gt,Measured.map]
      specialize ih (s+(d+d))
      rw [grid] at ih
      rw [show s+d+(d+d)=s+(d+d)+d by omega,ih,Int.add_assoc s d d]
      simp only [Measured.mk.injEq, true_and]
      omega

theorem join_interleaved (s d : ℤ) (pos : 0 < d) (n : ℕ) :
    join (grid s (d+d) n) (grid (s+d) (d+d) n) = ⟨0,2*n-1⟩ := by
  induction n generalizing s with
  | zero => rw [grid,grid,join]; rfl
  | succ n ih =>
    have lt := compare_lt_iff_lt.mpr (show s < s+d by omega)
    rw [grid,grid,join]
    simp only [Measured.bind,tick,lt]
    cases n with
    | zero => rw [grid, join]; rfl
    | succ n =>
      have gt := compare_gt_iff_gt.mpr (show s+d < s+(d+d) by omega)
      rw [grid,join]
      simp only [Measured.bind,tick,gt]
      specialize ih (s+(d+d))
      rw [grid] at ih
      rw [show s+d+(d+d)=s+(d+d)+d by omega,ih]
      simp only [Measured.mk.injEq, true_and]
      omega

end AlgorithmAnalysis.CountJoin
