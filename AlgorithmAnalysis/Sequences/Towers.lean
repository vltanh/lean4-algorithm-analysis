module
public import AlgorithmAnalysis.Sequences.ChainCover
public import Mathlib.Data.List.Induction

/-!
# Patience sorting for a minimum chain cover

A key goes on the first pile with a strictly larger top. The other piles
retain their order. Each top stores a pointer, represented by a shared
list tail, to a nondecreasing subsequence ending on the preceding pile
when this key arrived. The final pile certifies the minimum pile count.
-/

@[expose] public section
namespace AlgorithmAnalysis.Towers
open Boundary

structure Pile (α : Type) where
  top : Item α
  below : Column α
  previous : Column α

abbrev Table (α : Type) := Array (Pile α)
variable {α : Type}

def Pile.column (p : Pile α) : Column α := p.top::p.below
def Pile.path (p : Pile α) : Column α := p.top::p.previous
def columns (a : Table α) := a.toList.map Pile.column

def path (a : Table α) : ℕ → Column α
  | 0 => []
  | k+1 => (a[k]?.map Pile.path).getD []

def entry (a : Table α) (x : Item α) (i : ℕ) : Pile α :=
  ⟨x,(a[i]?.map Pile.column).getD [],path a i⟩

def write (a : Table α) (i : ℕ) (p : Pile α) :=
  if h : i < a.size then a.set i p else a.push p

theorem get_write (a : Table α) (p : Pile α) {i : ℕ} (le : i ≤ a.size) (j : ℕ) :
    (write a i p)[j]? = if i = j then some p else a[j]? := by
  rw [write]
  split
  · exact Array.getElem?_set _
  next out =>
    have e : i = a.size := by omega
    simp only [Array.getElem?_push,e,eq_comm (a := j) (b := a.size)]

theorem size_write (a : Table α) (p : Pile α) (i : ℕ) :
    a.size ≤ (write a i p).size := by
  rw [write]
  split <;> simp

variable [LinearOrder α] {a : Table α} {xs : List α} {x : α} {i : ℕ}

def Ordered (a : Table α) :=
  ∀ (i j : ℕ) (p q : Pile α), i ≤ j → a[i]? = some p → a[j]? = some q → p.top.1 ≤ q.top.1

structure Cut (a : Table α) (x : α) (i : ℕ) : Prop where
  bound : i ≤ a.size
  split : ∀ j p, a[j]? = some p → (j < i ↔ p.top.1 ≤ x)

def taller (a : Table α) (x : α) (j : ℕ) :=
  match a[j]? with
  | some p => decide (x < p.top.1)
  | none => true

theorem Ordered.monotone (o : Ordered a) (x : α) : Monotone (taller a x) := by
  intro i j le
  cases e : a[j]? with
  | none => simp [taller,e]
  | some q =>
    have h := (Array.getElem?_eq_some_iff.mp e).choose
    have l := Array.getElem?_eq_getElem (le.trans_lt h)
    rw [Bool.le_iff_imp]
    simp only [taller,l,e,decide_eq_true_eq]
    exact fun small => small.trans_le (o i j _ q le l e)

def locate (a : Table α) (x : α) := binary (taller a x) 0 a.size

theorem Ordered.locate_spec (o : Ordered a) (x : α) :
    (locate a x).Ensures (Nat.clog 2 (a.size+1)) (Cut a x) := by
  have mono := o.monotone x
  obtain ⟨cost,_,size,before,last⟩ := binary_spec mono 0 a.size
  refine ⟨cost,by simpa [locate] using size,fun j p e => ?_⟩
  have hj := (Array.getElem?_eq_some_iff.mp e).choose
  have eq : taller a x j = false ↔ p.top.1 ≤ x := by simp [taller,e]
  rw [← eq]
  constructor
  · exact before _ (Nat.zero_le _)
  · intro no
    by_contra n
    have le : (binary (taller a x) 0 a.size).value ≤ j := Nat.le_of_not_gt n
    exact Bool.eq_false_iff.mp (earlier_false mono le no) (last (by omega))

def put (a : Table α) (y : Item α) (i : ℕ) := write a i (entry a y i)

theorem Cut.ordered (cut : Cut a x i) (o : Ordered a) (n : ℕ) :
    Ordered (put a (x,n) i) := by
  intro j k p q jk left right
  rw [put,get_write _ _ cut.bound] at left right
  split at left
  next ij =>
    obtain rfl := Option.some.inj left
    split at right
    · obtain rfl := Option.some.inj right
      exact le_rfl
    next ne =>
      exact (lt_of_not_ge (mt (cut.split _ _ right).mpr (by omega))).le
  next ne =>
    split at right
    next ik =>
      obtain rfl := Option.some.inj right
      exact (cut.split _ _ left).mp (by omega)
    · exact o j k p q jk left right

theorem Cut.place (cut : Cut a x i) (v : Cover xs (columns a)) :
    Cover (xs ++ [x]) (columns (put a (x,xs.length) i)) := by
  rw [put,write]
  split
  next h =>
    have g := Array.getElem?_eq_getElem h
    have lt : x < a[i].top.1 := lt_of_not_ge (mt (cut.split _ _ g).mpr (Nat.lt_irrefl _))
    have len : i < a.toList.length := by simpa using h
    have eq := List.take_append_drop i a.toList
    rw [List.drop_eq_getElem_cons len, Array.getElem_toList] at eq
    rw [columns,← eq,List.map_append,List.map_cons] at v
    rw [columns,Array.toList_set,List.set_eq_take_cons_drop _ len,
      List.map_append,List.map_cons]
    simp only [entry,g,Option.map_some,Option.getD_some,Pile.column]
    exact v.place lt
  next out =>
    have e : a[i]? = none := Array.getElem?_eq_none (by omega)
    simp only [columns,Array.toList_push,List.map_append,List.map_singleton,entry,
      e,Option.map_none,Option.getD_none,Pile.column]
    exact v.start x


structure Valid (xs : List α) (a : Table α) : Prop where
  order : Ordered a
  cover : Cover xs (columns a)
  trace : ∀ (j : ℕ) (p : Pile α), a[j]? = some p →
    Rising xs p.path.reverse ∧ p.path.length = j+1 ∧ ∀ z ∈ p.path, z.1 ≤ p.top.1

theorem valid_empty : Valid ([] : List α) #[] := by
  refine ⟨?_,⟨.nil,?_⟩,?_⟩ <;> simp [Ordered,columns]

theorem Valid.path_spec (v : Valid xs a) (le : i ≤ a.size) :
    Rising xs (path a i).reverse ∧ (path a i).length = i := by
  cases i with
  | zero => exact ⟨⟨List.nil_sublist _,List.Pairwise.nil⟩,rfl⟩
  | succ j =>
    have e := Array.getElem?_eq_getElem (show j < a.size by omega)
    rw [path,e]
    have h := v.trace j _ e
    exact ⟨h.1,h.2.1⟩

theorem Valid.cap (v : Valid xs a) (c : Cut a x i) : ∀ z ∈ path a i, z.1 ≤ x := by
  cases i with
  | zero => simp [path]
  | succ j =>
    have b := c.bound
    have e := Array.getElem?_eq_getElem (show j < a.size by omega)
    have le := (c.split _ _ e).mp (Nat.lt_succ_self j)
    rw [path,e]
    exact fun z m => ((v.trace j _ e).2.2 _ m).trans le

theorem Valid.put_spec (v : Valid xs a) (c : Cut a x i) :
    Valid (xs ++ [x]) (put a (x,xs.length) i) := by
  refine ⟨c.ordered v.order _,c.place v.cover,fun j p e => ?_⟩
  rw [put,get_write _ _ c.bound] at e
  split at e
  next ij =>
    subst j
    obtain rfl := Option.some.inj e
    obtain ⟨rise,len⟩ := v.path_spec c.bound
    have cap := v.cap c
    simp only [entry,Pile.path,List.reverse_cons,List.length_cons,len,List.forall_mem_cons]
    refine ⟨⟨?_,?_⟩,trivial,le_rfl,cap⟩
    · rw [List.zipIdx_append,List.zipIdx_singleton,Nat.zero_add]
      exact rise.sub.append_right _
    · refine List.pairwise_append.mpr ⟨rise.sorted,List.pairwise_singleton _ _,?_⟩
      intro z m y hy
      rw [List.mem_singleton.mp hy]
      exact cap _ (List.mem_reverse.mp m)
  next ne =>
    obtain ⟨rise,rest⟩ := v.trace j p e
    refine ⟨⟨?_,rise.sorted⟩,rest⟩
    rw [List.zipIdx_append]
    exact rise.sub.trans (List.sublist_append_left _ _)

def push (a : Table α) (p : Item α) :=
  (locate a p.1).map (put a p)

def build (xs : List α) : Measured Probe (Table α) :=
  xs.zipIdx.foldl (fun t p => t.bind (push · p)) (.pure #[])

theorem build_spec (xs : List α) :
    Valid xs (build xs).value ∧
    (build xs).cost ≤ xs.length * Nat.clog 2 ((build xs).value.size+1) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨valid_empty,Nat.zero_le _⟩
  | append_singleton xs x ih =>
    obtain ⟨v,c⟩ := ih
    obtain ⟨bill,cut⟩ := v.order.locate_spec x
    have step : build (xs ++ [x]) = (build xs).bind (push · (x,xs.length)) := by
      simp [build,List.zipIdx_append,List.foldl_append]
    rw [step]
    refine ⟨v.put_spec cut,?_⟩
    simp only [Measured.bind,push,Measured.map,List.length_append,List.length_singleton]
    have le : (build xs).value.size ≤
        (put (build xs).value (x,xs.length) (locate (build xs).value x).value).size :=
      size_write _ _ _
    exact (Nat.add_le_add c bill).trans (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.succ_le_succ le)))

def solve (xs : List α) :=
  (build xs).map fun a => (columns a,(path a a.size).reverse)

structure Optimal (xs : List α) (cols : List (Column α)) (ys : Column α) : Prop where
  cover : Cover xs cols
  witness : Rising xs ys
  equal : cols.length = ys.length
  fewest : ∀ cs, Cover xs cs → cols.length ≤ cs.length
  longest : ∀ zs, Rising xs zs → zs.length ≤ ys.length

theorem solve_spec (xs : List α) :
    let z := solve xs
    Optimal xs z.value.1 z.value.2 ∧
    z.cost ≤ xs.length * Nat.clog 2 (z.value.1.length+1) := by
  obtain ⟨valid,cost⟩ := build_spec xs
  obtain ⟨w,len⟩ := valid.path_spec le_rfl
  have eq : (columns (build xs).value).length =
      (path (build xs).value (build xs).value.size).reverse.length := by
    simp [columns,len]
  refine ⟨⟨valid.cover,w,eq,fun cs hc => ?_,fun zs hz => ?_⟩,?_⟩
  · exact eq.trans_le (hc.lower_bound w)
  · exact (valid.cover.lower_bound hz).trans_eq eq
  · simpa [solve,Measured.map,columns] using cost

end AlgorithmAnalysis.Towers
