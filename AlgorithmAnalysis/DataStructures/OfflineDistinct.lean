module
public import AlgorithmAnalysis.DataStructures.Distinct
public import AlgorithmAnalysis.Core.Joint

/-!
# Distinct counts offline

Group requests by their exclusive right endpoint. The sweep maintains one
Fenwick root and an array of last positions. Each bucket is answered as soon
as that prefix is reached. The simulation with the persistent index uses
the shared latest-marker invariant, while only the answers are retained.
-/

@[expose] public section
namespace AlgorithmAnalysis.OfflineDistinct
open Fenwick Measured RankCarry Finset

abbrev Query := ℕ × ℕ
abbrev Buckets := Array (List ℕ)

def bucket (qs : List Query) (r : ℕ) :=
  (qs.filter (fun q => q.2 == r)).map Prod.fst

inductive Placement | request

def group (n : ℕ) : List Query → Measured Placement Buckets
  | [] => .pure (Array.replicate (n+1) [])
  | (l,r)::qs => (group n qs).bind fun a => tick Placement (a.modify r (l::·))

theorem group_spec (n : ℕ) (qs : List Query) :
    let z := group n qs
    z.cost = qs.length ∧ ∀ r ≤ n, z.value[r]? = some (bucket qs r) := by
  induction qs with
  | nil =>
    refine ⟨rfl,fun r h => ?_⟩
    simp [group,Measured.pure,bucket,h]
  | cons q qs ih =>
    obtain ⟨l,k⟩ := q
    refine ⟨by simp [group,Measured.bind,tick,ih.1],fun r h => ?_⟩
    simp only [group,Measured.bind,tick,Array.getElem?_modify,ih.2 r h,
      bucket,List.filter_cons,beq_iff_eq]
    split <;> rfl

structure State where
  tree : Tree
  last : Array ℕ
  marks : ℕ

structure Tracks (s : State) (k : ℕ) (z : Measured Write Distinct.State) : Prop where
  tree : s.tree = z.value.tree
  size : s.last.size = k
  last : ∀ x < k, s.last[x]? = some (z.value.last x)
  marks : s.marks = z.value.marks

def zero (n k : ℕ) : State :=
  ⟨(buildFrom n (fun _ => 0)).value,Array.replicate k 0,0⟩

def push (i : ℕ) (s : State) (x : ℕ) : Measured Write State :=
  let j := s.last[x]?.getD 0
  (Distinct.erase s.tree j).bind fun t =>
    (Fenwick.add t i 1).map fun u =>
      ⟨u,s.last.setIfInBounds x (i+1),s.marks+(if j=0 then 1 else 2)⟩

variable {n k : ℕ} {s : State} {xs : List ℕ}

theorem track_push (t : Tracks s k (Distinct.index n xs)) (size : xs.length ≤ n)
    {x : ℕ} (hx : x < k) :
    let z := push xs.length s x
    Tracks z.value k (Distinct.index n (xs++[x])) ∧
    (Distinct.index n xs).cost + z.cost = (Distinct.index n (xs++[x])).cost := by
  have e : Distinct.index n (xs++[x]) =
      (Distinct.index n xs).bind (Distinct.step · x) := by simp [Distinct.index]
  have sz := (Distinct.index_spec n xs size).1.size
  rw [e]
  simp only [push,Distinct.step,Measured.bind,Measured.map,t.tree,t.last x hx,
    Option.getD_some,sz,Nat.add_sub_cancel,t.marks]
  refine ⟨⟨rfl,by rw [Array.size_setIfInBounds,t.size],?_,rfl⟩,trivial⟩
  intro y hy
  rw [Array.getElem?_setIfInBounds,t.size]
  by_cases h : x=y
  · subst y; simp [hx]
  · simp [h,Ne.symm h,t.last y hy]

def ask (i : ℕ) (s : State) (l : ℕ) : Measured Read ℤ :=
  (prefixSum s.tree l).map fun v => ((2*i - s.marks : ℕ) : ℤ)-v

theorem ask_spec (t : Tracks s k (Distinct.index n xs)) (size : xs.length ≤ n)
    {l : ℕ} (hl : l ≤ xs.length) :
    (ask xs.length s l).value = ((xs.drop l).toFinset.card : ℤ) ∧
    (ask xs.length s l).cost = pop l := by
  have v := (Distinct.index_spec n xs size).1
  obtain ⟨f,r,u⟩ := v.correct
  obtain ⟨one,c,_⟩ := r.prefix_spec (hl.trans size)
  have all := u 0 (by omega)
  rw [sum_Ico_eq_sub _ (Nat.zero_le _),List.drop_zero] at all
  simp at all
  have h := u l (hl.trans size)
  rw [sum_Ico_eq_sub _ (hl.trans size),all] at h
  have eq : 2*xs.length - s.marks = xs.toFinset.card := by
    rw [t.marks]
    have := v.marks
    omega
  simp only [ask,Measured.map,t.tree,one,c,eq,h,and_self]

def row (b : Buckets) (i : ℕ) (s : State) :=
  batch (ask i s) (b[i]?.getD [])

def answers (xs : List ℕ) (ls : List ℕ) :=
  ls.map fun l => ((xs.drop l).toFinset.card : ℤ)

theorem row_spec (t : Tracks s k (Distinct.index n xs)) (size : xs.length ≤ n)
    {b : Buckets} {ls : List ℕ} (e : b[xs.length]? = some ls) (h : ∀ l ∈ ls, l ≤ xs.length) :
    (row b xs.length s).value = answers xs ls ∧
    (row b xs.length s).cost = (ls.map pop).sum := by
  simp only [row,e,Option.getD_some]
  obtain ⟨a,c⟩ := batch_exact (ask xs.length s) ls
  exact ⟨a.trans (List.map_congr_left (fun l hl => (ask_spec t size (h l hl)).1)),
    c.trans (congrArg List.sum (List.map_congr_left (fun l hl => (ask_spec t size (h l hl)).2)))⟩

inductive Event | read | write

abbrev Output := Array (List ℤ)
abbrev Acc := State × Output

def readRow (b : Buckets) (s : State) (a : Output) : Joint Event Acc :=
  let z := row b a.size s
  ⟨(s,a.push z.value),fun | .read => z.cost | .write => 0⟩

def advance (b : Buckets) (p : Acc) (x : ℕ) : Joint Event Acc :=
  let z := push (p.2.size-1) p.1 x
  let u := readRow b z.value p.2
  ⟨u.value,fun | .read => u.cost .read | .write => z.cost⟩

def sweep (n k : ℕ) (b : Buckets) (xs : List ℕ) :=
  xs.foldl (fun z x => z.bind (advance b · x)) (readRow b (zero n k) #[])

def reads (qs : List Query) (m : ℕ) :=
  ((List.range (m+1)).map fun r => ((bucket qs r).map pop).sum).sum

private theorem single (r m w : ℕ) :
    ((List.range m).map fun i => if r=i then w else 0).sum = if r<m then w else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.sum_range_succ,ih]
    split_ifs <;> omega

theorem reads_eq (qs : List Query) (n : ℕ) (le : ∀ q ∈ qs, q.2 ≤ n) :
    reads qs n = (qs.map fun q => pop q.1).sum := by
  induction qs with
  | nil => simp [reads, bucket]
  | cons q qs ih =>
    have e (i : ℕ) : ((bucket (q::qs) i).map pop).sum =
        (if q.2 = i then pop q.1 else 0) + ((bucket qs i).map pop).sum := by
      simp only [bucket,List.filter_cons,beq_iff_eq]
      split <;> simp
    obtain ⟨h,b⟩ := List.forall_mem_cons.mp le
    unfold reads at *
    simp only [e,List.sum_map_add,single,ite_eq_left (Nat.lt_succ_of_le h),ih b,List.map_cons,List.sum_cons]

structure Valid (z : Joint Event Acc) (n k : ℕ) (xs : List ℕ) (qs : List Query) : Prop where
  tracked : Tracks z.value.1 k (Distinct.index n xs)
  size : z.value.2.size = xs.length+1
  rows : ∀ r ≤ xs.length, z.value.2[r]? = some (answers (xs.take r) (bucket qs r))
  writes : z.cost .write = (Distinct.index n xs).cost
  read : z.cost .read = reads qs xs.length

theorem valid (items : ∀ x ∈ xs, x < k) (size : xs.length ≤ n)
    {qs : List Query} (qsok : ∀ q ∈ qs, q.1 ≤ q.2 ∧ q.2 ≤ n) :
    Valid (sweep n k (group n qs).value xs) n k xs qs := by
  let b := (group n qs).value
  have inRow (r : ℕ) (l : ℕ) (h : l ∈ bucket qs r) : l ≤ r := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,e⟩ := List.mem_filter.mp hq
    rw [← beq_iff_eq.mp e]
    exact (qsok q m).1
  have index := (group_spec n qs).2
  induction xs using List.reverseRecOn with
  | nil =>
    have v : Tracks (zero n k) k (Distinct.index n []) :=
      ⟨rfl,Array.size_replicate,fun x hx => by simp [zero,hx,Distinct.index,Distinct.start,Measured.pure],rfl⟩
    obtain ⟨a,c⟩ := row_spec v size (index _ size) (inRow _)
    refine ⟨v,rfl,?_,rfl,?_⟩
    · intro r hr
      have : r=0 := by simpa using hr
      subst r
      exact congrArg some a
    · simpa [reads,sweep,readRow] using c
  | append_singleton xs x ih =>
    rw [List.forall_mem_append] at items
    rw [List.length_append,List.length_singleton] at size
    have v := ih items.1 (by omega)
    have u := track_push v.tracked (by omega) (items.2 x (by simp))
    obtain ⟨a,c⟩ := row_spec u.1 (by simpa using size) (index _ (by simpa using size)) (inRow _)
    simp only [List.length_append,List.length_singleton] at a c
    have ext : sweep n k b (xs++[x]) = (sweep n k b xs).bind (advance b · x) := by
      simp [sweep]
    rw [ext]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [Joint.bind,advance,readRow,b,v.size,Nat.add_sub_cancel] using
        (show Tracks _ k (Distinct.index n (xs++[x])) from u.1)
    · simp [Joint.bind,advance,readRow,b,v.size]
    · intro r hr
      simp only [Joint.bind,advance,readRow,b,v.size,Nat.add_sub_cancel,Array.getElem?_push]
      by_cases e : r=xs.length+1
      · rw [ite_eq_left e,e,a,List.take_of_length_le (by simp)]
      · have lt : r ≤ xs.length := by simp at hr; omega
        rw [ite_eq_right e,List.take_append_of_le_length lt,v.rows r lt]
    · simp only [Joint.bind,Pi.add_apply,advance,b,v.size,Nat.add_sub_cancel,v.writes]
      exact u.2
    · simp only [Joint.bind,Pi.add_apply,advance,readRow,b,v.size,Nat.add_sub_cancel,c,
        v.read,reads,List.length_append,List.length_singleton]
      rw [List.sum_range_succ _ (xs.length+1)]

def solve (k : ℕ) (xs : List ℕ) (qs : List Query) : Joint Event Output :=
  (sweep xs.length k (group xs.length qs).value xs).map Prod.snd

theorem solve_spec (items : ∀ x ∈ xs, x < k) {qs : List Query}
    (qsok : ∀ q ∈ qs, q.1 ≤ q.2 ∧ q.2 ≤ xs.length) :
    let z := solve k xs qs
    z.value.size = xs.length+1 ∧
    (∀ r ≤ xs.length, z.value[r]? = some (answers (xs.take r) (bucket qs r))) ∧
    z.cost .read = (qs.map fun q => pop q.1).sum ∧
    z.cost .write ≤ (2*xs.length-xs.toFinset.card) * bits xs.length := by
  have v := valid items le_rfl qsok
  exact ⟨v.size,v.rows,v.read.trans (reads_eq qs _ (fun q h => (qsok q h).2)),
    v.writes.le.trans (Distinct.changes _ _ le_rfl).2⟩

end AlgorithmAnalysis.OfflineDistinct
