module
public import AlgorithmAnalysis.DataStructures.Fenwick

/-! Persistent latest-occurrence markers. A version is retained at every
prefix. The accounting charges logical Fenwick cells, excluding the last
position map, initialization and physical array copies. -/
@[expose] public section
namespace AlgorithmAnalysis.Distinct
open Fenwick Measured Finset RankCarry

structure State where
  tree : Tree
  last : ℕ → ℕ
  marks : ℕ
  roots : Array (Tree × ℕ)

def start (n : ℕ) : State :=
  let t := (buildFrom n (fun _ => 0)).value
  ⟨t,fun _ => 0,0,#[(t,0)]⟩

def erase (t : Tree) (k : ℕ) : Measured Write Tree :=
  if k=0 then .pure t else Fenwick.add t (k-1) (-1)

def step (s : State) (a : ℕ) : Measured Write State :=
  let i := s.roots.size-1
  let k := s.last a
  (erase s.tree k).bind fun t => (Fenwick.add t i 1).map fun u =>
    let m := s.marks+(if k=0 then 1 else 2)
    ⟨u,fun x => if x=a then i+1 else s.last x,m,s.roots.push (u,2*(i+1)-m)⟩

def index (n : ℕ) (xs : List ℕ) : Measured Write State :=
  xs.foldl (fun z x => z.bind (step · x)) (.pure (start n))

def Correct (t : Tree) (n : ℕ) (xs : List ℕ) :=
  ∃ f, Represents t n f ∧ ∀ l ≤ n, (∑ i ∈ Ico l n, f i) = ((xs.drop l).toFinset.card : ℤ)

structure Valid (s : State) (n : ℕ) (xs : List ℕ) : Prop where
  correct : Correct s.tree n xs
  last : ∀ x l, l < s.last x ↔ x ∈ xs.drop l
  marks : s.marks + xs.toFinset.card = 2*xs.length
  size : s.roots.size = xs.length+1
  versions : ∀ r ≤ xs.length, ∃ t, s.roots[r]? = some (t,(xs.take r).toFinset.card) ∧ Correct t n (xs.take r)

theorem erase_spec {n : ℕ} {t : Tree} {f : ℕ → ℤ} (ok : Represents t n f)
    (k : ℕ) (kn : k ≤ n) :
    let z := erase t k
    z.cost ≤ (if k=0 then 0 else bits n) ∧
      ∃ g, Represents z.value n g ∧ ∀ l ≤ n,
        (∑ i ∈ Ico l n, g i) = (∑ i ∈ Ico l n, f i) - (if l < k then 1 else 0) := by
  unfold erase
  split
  next h =>
    subst k
    exact ⟨le_rfl,f,ok,fun l _ => by simp⟩
  next h =>
    obtain ⟨a,c,_⟩ := ok.add_spec (k-1) (-1)
    refine ⟨c,_,a,?_⟩
    intro l hl
    rw [sum_Ico_eq_sub _ hl,sum_Ico_eq_sub _ hl,RangeSums.sum_bump,RangeSums.sum_bump]
    split_ifs <;> omega

private theorem snoc (xs : List ℕ) (a l : ℕ) (h : l ≤ xs.length) :
    ((xs++[a]).drop l).toFinset = insert a (xs.drop l).toFinset := by
  rw [List.drop_append_of_le_length h]
  ext x
  simp

theorem Valid.step_spec {s n xs} (ok : Valid s n xs) (a : ℕ) (h : xs.length < n) :
    Valid (step s a).value n (xs++[a]) ∧
    (step s a).cost ≤ (if s.last a=0 then 1 else 2)*bits n := by
  obtain ⟨f,rep,v⟩ := ok.correct
  have bound : ∀ x, s.last x ≤ xs.length := by
    intro x
    have := ok.last x xs.length
    simp at this
    exact this
  obtain ⟨e,g,gr,u⟩ := erase_spec rep (s.last a) ((bound a).trans h.le)
  obtain ⟨b,c,_⟩ := gr.add_spec xs.length 1
  have corr : Correct (Fenwick.add (erase s.tree (s.last a)).value xs.length 1).value
      n (xs++[a]) := by
    refine ⟨_,b,?_⟩
    intro l hl
    have inc : (∑ i ∈ Ico l n, RangeSums.bump g xs.length 1 i) =
        (∑ i ∈ Ico l n, g i) + (if l ≤ xs.length then 1 else 0) := by
      rw [sum_Ico_eq_sub _ hl,sum_Ico_eq_sub _ hl,RangeSums.sum_bump,RangeSums.sum_bump]
      split_ifs <;> omega
    rw [inc,u l hl,v l hl]
    by_cases le : l ≤ xs.length
    · rw [snoc xs a l le]
      by_cases mem : a ∈ (xs.drop l).toFinset
      · have lt := (ok.last a l).mpr (List.mem_toFinset.mp mem)
        rw [insert_eq_of_mem mem]
        simp [le,lt]
      · have lt : ¬ l < s.last a := fun p => mem (List.mem_toFinset.mpr ((ok.last a l).mp p))
        rw [card_insert_of_notMem mem]
        simp [le,lt]
    · have := bound a
      rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by simp; omega)]
      simp [le,show ¬ l < s.last a by omega]
  have marks : s.marks + (if s.last a=0 then 1 else 2) + (xs++[a]).toFinset.card =
      2*(xs++[a]).length := by
    have old := ok.marks
    have m := ok.last a 0
    rw [List.drop_zero] at m
    have ext := snoc xs a 0 (by omega)
    simp only [List.drop_zero] at ext
    simp only [List.length_append,List.length_singleton,ext]
    by_cases mem : a ∈ xs.toFinset
    · rw [insert_eq_of_mem mem]
      have := m.mpr (List.mem_toFinset.mp mem)
      split <;> omega
    · rw [card_insert_of_notMem mem]
      have : ¬ 0 < s.last a := fun p => mem (List.mem_toFinset.mpr (m.mp p))
      split <;> omega
  simp only [step,Measured.bind,Measured.map,ok.size,Nat.add_sub_cancel]
  refine ⟨⟨corr,?_,?_,?_,?_⟩,?_⟩
  · intro x l
    by_cases le : l ≤ xs.length
    · rw [List.drop_append_of_le_length le,List.mem_append,List.mem_singleton]
      dsimp
      by_cases eq : x=a
      · simp [eq,le]
      · simp [eq,ok.last]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]
      have := bound x
      dsimp; split <;> simp <;> omega
  · exact marks
  · simp [ok.size]
  · intro r hr
    simp only [List.length_append,List.length_singleton] at hr
    simp only [Array.getElem?_push,ok.size]
    by_cases eq : r=xs.length+1
    · rw [ite_eq_left eq,List.take_of_length_le (by simp; omega)]
      simp only [List.length_append,List.length_singleton] at marks
      refine ⟨_,?_,corr⟩
      congr 2
      omega
    · rw [ite_eq_right eq,List.take_append_of_le_length (by omega)]
      exact ok.versions _ (by omega)
  · by_cases k : s.last a = 0
    · rw [ite_eq_left k,one_mul]
      rw [ite_eq_left k] at e
      exact (Nat.add_le_add e c).trans (by simp)
    · rw [ite_eq_right k,two_mul]
      rw [ite_eq_right k] at e
      exact Nat.add_le_add e c

theorem index_spec (n : ℕ) (xs : List ℕ) (h : xs.length ≤ n) :
    let z := index n xs
    Valid z.value n xs ∧ z.cost ≤ z.value.marks * bits n := by
  induction xs using List.reverseRecOn with
  | nil =>
    have ok : Correct (start n).tree n [] :=
      ⟨_,(buildFrom_spec n (fun _ => 0)).1,fun l _ => by simp⟩
    refine ⟨⟨ok,by simp [index,Measured.pure,start],rfl,rfl,?_⟩,Nat.zero_le _⟩
    intro r hr
    have : r=0 := by simpa using hr
    subst r
    exact ⟨_,rfl,ok⟩
  | append_singleton xs a ih =>
    simp only [List.length_append,List.length_singleton] at h
    obtain ⟨v,c⟩ := ih (by omega)
    obtain ⟨e,b⟩ := v.step_spec a h
    have ext : index n (xs++[a]) = (index n xs).bind (step · a) := by
      simp [index]
    rw [ext]
    refine ⟨e,?_⟩
    change (index n xs).cost + (step (index n xs).value a).cost ≤
      ((index n xs).value.marks + (if (index n xs).value.last a=0 then 1 else 2))*bits n
    rw [Nat.add_mul]
    exact Nat.add_le_add c b

def query (s : State) (n l r : ℕ) :=
  Fenwick.query ((s.roots[r]?.getD (.empty,0)).1) l n

theorem Valid.query_spec {s n xs} (ok : Valid s n xs) {l r : ℕ} (lr : l ≤ r)
    (h : r ≤ xs.length) (cap : xs.length ≤ n) :
    (query s n l r).value = (((xs.take r).drop l).toFinset.card : ℤ) ∧
    (query s n l r).cost = pop l + pop n := by
  obtain ⟨t,eq,f,rep,v⟩ := ok.versions r h
  have le := lr.trans (h.trans cap)
  obtain ⟨a,b,_⟩ := rep.query_spec le le_rfl
  simp only [query,eq,Option.getD_some,a,b,v l le,and_self]

/-- Subtract the markers before l from the cached number of live markers. -/
def fast (s : State) (l r : ℕ) :=
  let z := s.roots[r]?.getD (.empty,0)
  (Fenwick.prefixSum z.1 l).map (fun a => (z.2 : ℤ)-a)

theorem Valid.fast_spec {s n xs} (ok : Valid s n xs) {l r : ℕ} (lr : l ≤ r)
    (h : r ≤ xs.length) (cap : xs.length ≤ n) :
    (fast s l r).value = (((xs.take r).drop l).toFinset.card : ℤ) ∧
    (fast s l r).cost = pop l := by
  obtain ⟨t,eq,f,rep,v⟩ := ok.versions r h
  have le := lr.trans (h.trans cap)
  obtain ⟨a,b,_⟩ := rep.prefix_spec le
  have total := v 0 (Nat.zero_le _)
  rw [sum_Ico_eq_sub _ (Nat.zero_le _),List.drop_zero] at total
  simp at total
  have val := v l le
  rw [sum_Ico_eq_sub _ le,total] at val
  simp [fast,eq,Measured.map,a,b,val]

theorem changes (n : ℕ) (xs : List ℕ) (h : xs.length ≤ n) :
    let z := index n xs
    z.value.marks = 2*xs.length - xs.toFinset.card ∧
    z.cost ≤ (2*xs.length - xs.toFinset.card) * bits n := by
  obtain ⟨ok,c⟩ := index_spec n xs h
  have marks := ok.marks
  have eq : (index n xs).value.marks = 2*xs.length - xs.toFinset.card := by omega
  exact ⟨eq,eq ▸ c⟩

end AlgorithmAnalysis.Distinct
