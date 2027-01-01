module
public import AlgorithmAnalysis.Advanced.HeapPaths

/-! Two ways to build a binary heap on a one-based array. The cost unit
is one downward or upward exchange. Functional writes to the array
specify the new values, independent of the representation of storage. -/

@[expose] public section
namespace AlgorithmAnalysis.HeapBuild
open Finset HeapPaths

abbrev Store := ℕ → ℕ

def put (a : Store) (i x : ℕ) : Store := fun j => if j = i then x else a j

def child (a : Store) (n i : ℕ) :=
  if 2*i+1 ≤ n ∧ a (2*i+1) < a (2*i) then 2*i+1 else 2*i

def sift (n i : ℕ) (a : Store) : Store × ℕ :=
  let j := child a n i
  if h : i < j ∧ j ≤ n ∧ a j < a i then
    let r := sift n j (put (put a i (a j)) j (a i))
    (r.1,r.2+1)
  else (a,0)
termination_by n-i
decreasing_by omega

theorem path (n i : ℕ) (a : Store) (hi : i ≤ n) : Down n i (sift n i a).2 := by
  rw [sift]
  dsimp only
  split
  · rename_i h
    apply Down.next (j := child a n i)
    · unfold child; split <;> simp
    · exact path n _ _ h.2.1
  · exact .stop hi
termination_by n-i
decreasing_by omega

def back (n : ℕ) (a : Store) : ℕ → Store × ℕ
  | 0 => (a,0)
  | k+1 =>
    let r := back n a k
    let s := sift n (n-k) r.1
    (s.1,r.2+s.2)

def steps (n : ℕ) (a : Store) (i : ℕ) := (sift n (i+1) (back n a (n-(i+1))).1).2

theorem account (n k : ℕ) (a : Store) (h : k ≤ n) :
    (back n a k).2 + ∑ i ∈ range (n-k), steps n a i =
      ∑ i ∈ range n, steps n a i := by
  induction k with
  | zero => simp [back]
  | succ k ih =>
    specialize ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega,sum_range_succ] at ih
    rw [back]
    dsimp only
    have eq : steps n a (n-(k+1)) = (sift n (n-k) (back n a k).1).2 := by
      unfold steps
      rw [show n-(k+1)+1=n-k by omega,show n-(n-k)=k by omega]
    rw [eq] at ih
    omega

theorem bottom_up (n : ℕ) (a : Store) :
    (back n a n).2 ≤ n - RankCarry.pop n := by
  have eq := account n n a le_rfl
  simp only [Nat.sub_self,range_zero,sum_empty,add_zero] at eq
  rw [eq]
  exact floyd n (steps n a) fun i hi => path _ _ _ hi

def up (a : Store) (i x : ℕ) : Store × ℕ :=
  if 1 < i ∧ x < a (i/2) then
    let r := up a (i/2) x
    (put r.1 i (a (i/2)),r.2+1)
  else (put a i x,0)
termination_by i

def Heap (a : Store) := ∀ i, 1 < i → a (i/2) ≤ a i

theorem ascend (a : Store) (i x : ℕ) (hp : Heap a) (small : ∀ j, x < a j)
    (pos : 0 < i) :
    (up a i x).2 = rise i ∧ Heap (up a i x).1 ∧
    (∀ j, x ≤ (up a i x).1 j ∧ (up a i x).1 j ≤ a j) ∧
    ∀ j, i < j → (up a i x).1 j = a j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [up,rise]
    by_cases b : 1 < i
    · obtain ⟨e,h,g,r⟩ := ih (i/2) (by omega) (by omega)
      simp only [b,small,true_and,ite_true,show ¬i ≤ 1 by omega,ite_false,e]
      refine ⟨?_,?_,?_⟩
      · intro j hj
        unfold put
        have p := hp i b
        have v := g (j/2)
        have w := g i
        have u := h j hj
        have m := r j
        have t := hp j hj
        split <;> split <;> grind
      · intro j
        have := hp i b
        have := g j
        unfold put; split <;> grind
      · intro j hj
        simp [put,show j ≠ i by omega,r j (by omega)]
    · have q : i = 1 := by omega
      subst i
      simp only [lt_self_iff_false,false_and,ite_false,le_refl,ite_true,true_and]
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have := hp j hj
        unfold put; split <;> split <;> grind
      · intro j
        unfold put; split <;> grind
      · intro j hj
        simp [put,show j ≠ 1 by omega]


/-- Insert n,n-1,...,1 into a fresh min-heap. Values beyond the
last occupied index are sentinels, never read as parents. -/
def descending (n : ℕ) : ℕ → Store × ℕ
  | 0 => (fun _ => n+1,0)
  | k+1 =>
    let r := descending n k
    let w := up r.1 (k+1) (n-k)
    (w.1,r.2+w.2)

theorem run (n k : ℕ) (le : k ≤ n) :
    Heap (descending n k).1 ∧ (∀ j, n+1-k ≤ (descending n k).1 j) ∧
    (descending n k).2 = ∑ i ∈ range k, rise (i+1) := by
  induction k with
  | zero => simp [descending,Heap]
  | succ k ih =>
    obtain ⟨hp,s,e⟩ := ih (by omega)
    obtain ⟨r,h,g,_⟩ := ascend (descending n k).1 (k+1) (n-k) hp
      (fun j => by have := s j; omega) (by omega)
    rw [descending,sum_range_succ]
    dsimp only
    exact ⟨h,fun j => by have := (g j).1; omega, by rw [e,r]⟩

theorem repeated (n : ℕ) :
    (n-n/2) * Nat.log 2 (n/2) ≤ (descending n n).2 ∧
    (descending n n).2 ≤ n * Nat.log 2 n := by
  rw [(run n n le_rfl).2.2]
  constructor
  · have h := sum_le_sum (s := range (n-n/2)) (f := fun _ => Nat.log 2 (n/2))
        (g := fun i => rise (n/2+i+1)) fun i _ => by
          rw [log_cost]
          exact Nat.log_mono_right (by omega)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] at h
    have e := sum_range_add (fun i => rise (i+1)) (n/2) (n-n/2)
    rw [show n/2+(n-n/2)=n by omega] at e
    rw [e]
    exact h.trans (by omega)
  · have h := sum_le_sum (s := range n) (g := fun _ => Nat.log 2 n)
        (f := fun i => rise (i+1)) fun i hi => by
          rw [log_cost]
          exact Nat.log_mono_right (mem_range.mp hi)
    simpa using h

end AlgorithmAnalysis.HeapBuild
