module
public import AlgorithmAnalysis.Sequences.Ordering

/-!
# Leftist priority queues and heapsort

The stored rank is the length of the right spine. Ordering the children
by rank bounds that spine even when the left subtree is deep. The charge
counts root key comparisons in meld.
-/

@[expose] public section
namespace AlgorithmAnalysis.Leftist
open AlgorithmAnalysis.Ordering

inductive Heap (α : Type)
  | empty
  | node (rank : ℕ) (key : α) (left right : Heap α)
  deriving Repr

namespace Heap
variable {α : Type} [LinearOrder α]

def rank : Heap α → ℕ
  | .empty => 0
  | .node n _ _ _ => n

def size : Heap α → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + size l + size r

def keys : Heap α → List α
  | .empty => []
  | .node _ x l r => x::(keys l ++ keys r)

def Valid : Heap α → Prop
  | .empty => True
  | .node n x l r => n = r.rank+1 ∧ r.rank ≤ l.rank ∧ l.Valid ∧ r.Valid ∧
      (∀ a ∈ l.keys, x ≤ a) ∧ (∀ a ∈ r.keys, x ≤ a)

def make (x : α) (a b : Heap α) : Heap α :=
  if b.rank ≤ a.rank then .node (b.rank+1) x a b else .node (a.rank+1) x b a

def meld : Heap α → Heap α → Measured Compare (Heap α)
  | .empty, h | h, .empty => .pure h
  | .node n x l r, .node m y u v =>
    (Measured.mk (decide (x ≤ y)) 1).bind fun first =>
      if first then (meld r (.node m y u v)).map (make x l)
      else (meld (.node n x l r) v).map (make y u)
termination_by a b => a.size + b.size
decreasing_by all_goals simp [size]; omega

def insert (h : Heap α) (x : α) := meld h (.node 1 x .empty .empty)

def load (l : List α) := Measured.fold insert .empty l

def drain : ℕ → Heap α → Measured Compare (List α)
  | 0, _ | _, .empty => .pure []
  | k+1, .node _ x l r =>
    (meld l r).bind fun t => (drain k t).map (x::·)

def sort (l : List α) := (load l).bind (drain l.length)

omit [LinearOrder α] in
theorem keys_length (h : Heap α) : h.keys.length = h.size := by
  induction h with
  | empty => rfl
  | node n x l r ihl ihr =>
    simp only [keys, List.length_cons, List.length_append, ihl, ihr, size]
    omega

def rightSpine : Heap α → ℕ
  | .empty => 0
  | .node _ _ _ r => r.rightSpine + 1

theorem rank_eq {h : Heap α} (v : h.Valid) : h.rank = h.rightSpine := by
  induction h with
  | empty => rfl
  | node n x l r _ ih =>
    obtain ⟨eq,_,_,vr,_⟩ := v
    rw [rank,rightSpine,eq,ih vr]

theorem rank_size {h : Heap α} (v : h.Valid) : 2 ^ h.rank ≤ h.size + 1 := by
  induction h with
  | empty => exact le_rfl
  | node n x l r ihl ihr =>
    obtain ⟨eq,le,vl,vr,_⟩ := v
    have left := (Nat.pow_le_pow_right (show 0 < 2 by decide) le).trans (ihl vl)
    have right := ihr vr
    simp only [rank.eq_2,size.eq_2,eq,Nat.pow_succ]
    omega

theorem rank_bound {h : Heap α} (v : h.Valid) : h.rank ≤ Nat.log 2 (h.size+1) :=
  Nat.le_log_of_pow_le (by decide) (rank_size v)

theorem make_spec {x : α} {a b : Heap α} (va : a.Valid) (vb : b.Valid)
    (la : ∀ t ∈ a.keys, x ≤ t) (lb : ∀ t ∈ b.keys, x ≤ t) :
    (make x a b).Valid ∧ (make x a b).keys.Perm (x :: (a.keys ++ b.keys)) := by
  unfold make
  split
  next le => exact ⟨⟨rfl,le,va,vb,la,lb⟩,.refl _⟩
  next ne => exact ⟨⟨rfl,le_of_not_ge ne,vb,va,lb,la⟩,List.perm_append_comm.cons _⟩

private theorem root_le {n : ℕ} {x : α} {l r : Heap α} (v : (node n x l r).Valid) :
    ∀ t ∈ (node n x l r).keys, x ≤ t := by
  obtain ⟨_,_,_,_,left,right⟩ := v
  simp only [keys, List.mem_cons, List.mem_append]
  rintro z (rfl | hl | hr)
  · exact le_rfl
  · exact left _ hl
  · exact right _ hr

private theorem rebuild {n : ℕ} {x : α} {l r b t : Heap α} (v : (node n x l r).Valid)
    (lower : ∀ z ∈ b.keys, x ≤ z) (vt : t.Valid) (p : t.keys.Perm (r.keys ++ b.keys)) :
    (make x l t).Valid ∧ (make x l t).keys.Perm ((node n x l r).keys ++ b.keys) := by
  obtain ⟨_,_,vl,_,left,right⟩ := v
  have lt : ∀ z ∈ t.keys, x ≤ z := by
    intro z hz
    rcases List.mem_append.mp (p.subset hz) with hr | hb
    · exact right z hr
    · exact lower z hb
  obtain ⟨ok,perm⟩ := make_spec vl vt left lt
  refine ⟨ok,perm.trans ?_⟩
  rw [keys,List.cons_append,List.append_assoc]
  exact (p.append_left _).cons _

/-- Once a heap is empty, meld makes no comparison against the remaining right spine. -/
theorem meld_bound {a b : Heap α} (ha : a.Valid) (hb : b.Valid) :
    (meld a b).Ensures (a.rank + b.rank - 1)
      (fun h => h.Valid ∧ h.keys.Perm (a.keys ++ b.keys)) := by
  induction a, b using meld.induct with
  | case1 b =>
    rw [meld, keys, List.nil_append]
    exact ⟨Nat.zero_le _,hb,.refl _⟩
  | case2 a ne =>
    rw [meld.eq_2 a ne, keys, List.append_nil]
    exact ⟨Nat.zero_le _,ha,.refl _⟩
  | case3 n x l r m y u v ihl ihr =>
    have ⟨eq₁,_,_,vr,_⟩ := ha
    have ⟨eq₂,_,_,vv,_⟩ := hb
    simp only [meld, Measured.Ensures, Measured.bind, decide_eq_true_eq, rank]
    split
    next le =>
      obtain ⟨cost,valid,perm⟩ := ihl vr hb
      simp only [rank.eq_2] at cost
      simp only [Measured.map]
      exact ⟨by omega, rebuild ha (fun z hz => le.trans (root_le hb z hz)) valid perm⟩
    next ne =>
      obtain ⟨cost,valid,perm⟩ := ihr ha vv
      simp only [rank.eq_2] at cost
      simp only [Measured.map]
      obtain ⟨ok,p⟩ := rebuild hb (fun z hz => (le_of_not_ge ne).trans (root_le ha z hz))
        valid (perm.trans List.perm_append_comm)
      exact ⟨by omega,ok,p.trans List.perm_append_comm⟩

theorem meld_spec {a b : Heap α} (ha : a.Valid) (hb : b.Valid) :
    (meld a b).Ensures (a.rank + b.rank) (fun h => h.Valid ∧ h.keys.Perm (a.keys ++ b.keys)) :=
  (meld_bound ha hb).weaken (Nat.sub_le _ _) (fun _ p => p)

theorem insert_spec {h : Heap α} (v : h.Valid) (x : α) :
    (insert h x).Ensures h.rank
      (fun t => t.Valid ∧ t.keys.Perm (h.keys ++ [x]) ∧ t.size = h.size + 1) := by
  have one : (node 1 x empty empty).Valid := by simp [Valid,rank,keys]
  obtain ⟨cost,ok,p⟩ := meld_bound v one
  change (insert h x).value.keys.Perm (h.keys ++ [x]) at p
  refine ⟨cost,ok,p,?_⟩
  simpa only [keys_length, List.length_append, List.length_singleton] using p.length_eq

theorem load_from {h : Heap α} (v : h.Valid) (l : List α) :
    (Measured.fold insert h l).Ensures (l.length * Nat.log 2 (h.size + l.length + 1))
      (fun t => t.Valid ∧ t.keys.Perm (h.keys ++ l)) := by
  induction l generalizing h with
  | nil =>
    rw [Measured.fold,List.append_nil]
    exact ⟨Nat.zero_le _,v,.refl _⟩
  | cons x xs ih =>
    obtain ⟨cost,ok,p,sz⟩ := insert_spec v x
    obtain ⟨more,vt,perm⟩ := ih ok
    rw [Measured.fold,List.length_cons,Nat.succ_mul]
    have bound := (cost.trans (rank_bound v)).trans
      (Nat.log_mono_right (by omega : h.size + 1 ≤ h.size + (xs.length + 1) + 1))
    rw [sz,show h.size + 1 + xs.length = h.size + (xs.length + 1) by omega] at more
    refine ⟨by simp only [Measured.bind]; omega,vt,perm.trans ?_⟩
    simpa only [List.append_assoc,List.singleton_append] using p.append_right xs

theorem load_spec (l : List α) :
    (load l).Ensures (l.length * (1 + Nat.log 2 (l.length+1)))
      (fun h => h.Valid ∧ h.keys.Perm l) := by
  apply (load_from (h := empty) (by trivial) l).weaken
  · simp only [size, Nat.zero_add]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact fun _ p => p

private theorem children_spec {n : ℕ} {x : α} {l r : Heap α} (v : (node n x l r).Valid) :
    (meld l r).Ensures (2 * Nat.log 2 ((node n x l r).size+1))
      (fun t => t.Valid ∧ t.keys.Perm (l.keys ++ r.keys) ∧
        t.size + 1 = (node n x l r).size ∧ ∀ z ∈ t.keys, x ≤ z) := by
  obtain ⟨_,_,vl,vr,left,right⟩ := v
  obtain ⟨cost,ok,perm⟩ := meld_spec vl vr
  simp only [size.eq_2]
  refine ⟨?_,ok,perm,?_,?_⟩
  · have bl := (rank_bound vl).trans
      (Nat.log_mono_right (by omega : l.size + 1 ≤ 1 + l.size + r.size + 1))
    have br := (rank_bound vr).trans
      (Nat.log_mono_right (by omega : r.size + 1 ≤ 1 + l.size + r.size + 1))
    omega
  · have sz := perm.length_eq
    rw [List.length_append,keys_length,keys_length,keys_length] at sz
    omega
  · intro z hz
    rcases List.mem_append.mp (perm.subset hz) with hl | hr
    · exact left _ hl
    · exact right _ hr

def extractMin : Heap α → Measured Compare (Option (α × Heap α))
  | .empty => .pure none
  | .node _ x l r => (meld l r).map fun t => some (x,t)

theorem extractMin_spec {h : Heap α} (v : h.Valid) :
    (extractMin h).Ensures (2 * Nat.log 2 (h.size + 1)) (fun out =>
      match out with
      | none => h = empty
      | some (x,t) => t.Valid ∧ (x::t.keys).Perm h.keys ∧ t.size+1 = h.size ∧
          ∀ y ∈ t.keys, x ≤ y) := by
  cases h with
  | empty => exact ⟨Nat.zero_le _, rfl⟩
  | node n x l r =>
    obtain ⟨cost,ok,perm,sz,least⟩ := children_spec v
    exact ⟨cost,ok,perm.cons _,sz,least⟩

theorem drain_spec {h : Heap α} (v : h.Valid) :
    (drain h.size h).Ensures (2*h.size*Nat.log 2 (h.size+1)) (Ordered h.keys) := by
  cases h with
  | empty => exact ⟨Nat.zero_le _, .refl _, .nil⟩
  | node n x l r =>
    obtain ⟨cost,ok,p,sz,least⟩ := children_spec v
    obtain ⟨more,sorted⟩ := drain_spec ok
    have mono := Nat.log_mono_right (b := 2) (Nat.le_succ ((meld l r).value.size+1))
    have total := more.trans (Nat.mul_le_mul_left _ mono)
    rw [Nat.succ_eq_add_one] at total
    rw [← sz] at cost ⊢
    rw [drain,Nat.mul_succ,Nat.add_mul]
    exact ⟨by simp only [Measured.bind, Measured.map]; omega,
      (sorted.cons least).perm (p.cons x)⟩
termination_by h.size
decreasing_by subst_vars; omega

theorem sort_bound (l : List α) :
    (sort l).Ensures (3 * l.length * Nat.log 2 (l.length+1)) (Ordered l) := by
  have h : (load l).Ensures (l.length * Nat.log 2 (l.length+1))
      (fun h => h.Valid ∧ h.keys.Perm l) := by
    simpa only [load, size, keys, Nat.zero_add, List.nil_append] using
      load_from (h := empty) (by trivial) l
  obtain ⟨cost,ok,p⟩ := h
  obtain ⟨more,sorted⟩ := drain_spec ok
  have sz := p.length_eq
  rw [keys_length] at sz
  rw [sz] at more sorted
  refine ⟨?_,sorted.perm p⟩
  simp only [sort, Measured.bind]
  rw [Nat.mul_assoc] at more ⊢
  omega

theorem sort_spec (l : List α) :
    (sort l).Ensures (l.length * (1 + 3 * Nat.log 2 (l.length+1))) (Ordered l) := by
  apply (sort_bound l).weaken _ (fun _ h => h)
  rw [Nat.mul_add,Nat.mul_comm 3,Nat.mul_assoc]
  omega

theorem sort_eq_mergeSort (l : List α) :
    (sort l).value = (Ordering.mergeSort l).value :=
  (sort_spec l).2.unique (Ordering.mergeSort_spec l).2

/-- A perfect tree whose keys increase by two on each level. -/
def perfect : ℕ → ℕ → Heap ℕ
  | _, 0 => empty
  | x, d+1 =>
    let child := perfect (x+2) d
    node (d+1) x child child

theorem perfect_spec (x d : ℕ) :
    (perfect x d).Valid ∧ (perfect x d).rank = d ∧ (perfect x d).size + 1 = 2 ^ d ∧
    ∀ z ∈ (perfect x d).keys, x ≤ z := by
  induction d generalizing x with
  | zero => simp [perfect, Valid, rank, size, keys]
  | succ d ih =>
    obtain ⟨ok,r,sz,lb⟩ := ih (x+2)
    have lower : ∀ z ∈ (perfect (x+2) d).keys, x ≤ z :=
      fun z hz => (by omega : x ≤ x+2).trans (lb z hz)
    have v : (perfect x (d+1)).Valid :=
      ⟨by rw [r], le_rfl, ok, ok, lower, lower⟩
    refine ⟨v,rfl,?_,root_le v⟩
    rw [perfect, size, Nat.pow_succ]
    omega

theorem rank_sharp (x d : ℕ) :
    (perfect x d).rank = Nat.log 2 ((perfect x d).size + 1) := by
  obtain ⟨_,r,sz,_⟩ := perfect_spec x d
  rw [r,sz,Nat.log_pow (by decide)]

/-- Keys of opposite parity interleave along the right spines.
For positive rank the last comparison leaves one node on the spines. -/
theorem meld_sharp (x d : ℕ) :
    (meld (perfect x d) (perfect (x+1) d)).cost = d + d - 1 := by
  induction d generalizing x with
  | zero => simp [perfect, meld, Measured.pure]
  | succ d ih =>
    rw [perfect.eq_2 x d, perfect.eq_2 (x+1) d, meld]
    simp only [Measured.bind, Measured.map, decide_eq_true (Nat.le_succ x), ite_true]
    cases d with
    | zero => simp [perfect, meld, Measured.pure]
    | succ d =>
      rw [perfect.eq_2 (x+2) d, meld]
      have lt : ¬ x+2 ≤ x+1 := by omega
      simp only [Measured.bind, Measured.map, decide_eq_false lt, Bool.false_eq_true, ite_false]
      change 1 + (1 + (meld (perfect (x+2) (d+1)) (perfect (x+2+1) (d+1))).cost) = _
      rw [ih]
      omega

end Heap
end AlgorithmAnalysis.Leftist
