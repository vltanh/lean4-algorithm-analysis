module
public import AlgorithmAnalysis.Sequences.Frequency

/-! Two subset-sum algorithms. A choice refers to positions, including repeated keys. -/
@[expose] public section
namespace AlgorithmAnalysis.SubsetSum
open AlgorithmAnalysis.Ordering Frequency Measured

/-- Number of positional subsets, by independent include/exclude recursion. -/
def ways : List ℤ → ℤ → ℕ
  | [], g => if g = 0 then 1 else 0
  | x::xs,g => ways xs g + ways xs (g-x)

def sums : List ℤ → List ℤ
  | [] => [0]
  | x::xs => let l := sums xs; l ++ l.map (x+·)

theorem size (xs : List ℤ) : (sums xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sums,ih,Nat.pow_succ,Nat.mul_two]

private theorem shifted (xs : List ℤ) (x g : ℤ) :
    (xs.map (x+·)).count g = xs.count (g-x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [List.count_cons,ih,show x+y=g ↔ y=g-x by omega]

theorem multiplicity (xs : List ℤ) (g : ℤ) : (sums xs).count g = ways xs g := by
  induction xs generalizing g with
  | nil => simp [sums,ways,List.count_cons,show 0=g ↔ g=0 from eq_comm]
  | cons x xs ih => rw [sums,List.count_append,shifted,ih,ih,ways]

def meet (xs ys : List ℤ) (g : ℤ) :=
  (indexed (sums ys) ((sums xs).map (g-·))).map List.sum

theorem meet_spec (xs ys : List ℤ) (g : ℤ) :
    (meet xs ys g).Ensures (indexBudget (2^ys.length) (2^xs.length))
      (fun z => z = ways (xs ++ ys) g) := by
  obtain ⟨cost,val⟩ := indexed_spec (sums ys) ((sums xs).map (g-·))
  refine ⟨by simpa [meet,Measured.map,size] using cost,?_⟩
  simp only [meet,Measured.map,val,List.map_map,Function.comp_def,multiplicity]
  clear cost val
  induction xs generalizing g with
  | nil => simp [sums]
  | cons x xs ih =>
    simp only [sums,List.map_append,List.map_map,Function.comp_def,List.sum_append,
      List.cons_append,ways,show ∀ a : ℤ, g-(x+a)=g-x-a by intro; omega,ih]

/-- Is s the sum of some sublist? -/
def makes : List ℕ → ℕ → Prop
  | [], s => s = 0
  | x::xs,s => makes xs s ∨ ∃ u, makes xs u ∧ s = x+u

theorem perm {xs ys : List ℕ} (p : xs.Perm ys) (s : ℕ) : makes xs s ↔ makes ys s := by
  induction p generalizing s with
  | nil => rfl
  | cons x _ ih => simp only [makes,ih]
  | swap x y l =>
    simp only [makes]
    constructor <;> rintro ((a|⟨u,m,rfl⟩)|⟨v,(b|⟨w,c,rfl⟩),rfl⟩)
    all_goals first
      | exact .inl (.inl a)
      | exact .inr ⟨u,.inl m,rfl⟩
      | exact .inl (.inr ⟨v,b,rfl⟩)
      | exact .inr ⟨_,.inr ⟨w,c,rfl⟩,by omega⟩
  | trans _ _ i j => exact (i s).trans (j s)

def gap : List ℕ → ℕ → Measured Compare ℕ
  | [],b => .pure (b+1)
  | x::xs,b => if x ≤ b+1 then
      let z := gap xs (b+x)
      ⟨z.value,z.cost+1⟩
    else ⟨b+1,1⟩

def reachable (xs : List ℕ) (b s : ℕ) := ∃ u, makes xs u ∧ u ≤ s ∧ s ≤ u+b

private theorem enlarge (xs : List ℕ) (b x s : ℕ) (h : x ≤ b+1) :
    reachable (x::xs) b s ↔ reachable xs (b+x) s := by
  unfold reachable
  simp only [makes]
  constructor
  · rintro ⟨u,(a|⟨v,a,rfl⟩),p,q⟩
    · exact ⟨u,a,p,by omega⟩
    · exact ⟨v,a,by omega,by omega⟩
  · rintro ⟨u,a,p,q⟩
    by_cases le : s ≤ u+b
    · exact ⟨u,.inl a,p,le⟩
    · exact ⟨x+u,.inr ⟨u,a,rfl⟩,by omega,by omega⟩

private theorem small (xs : List ℕ) (s : ℕ) (h : ∀ x ∈ xs, s < x)
    (hs : makes xs s) : s = 0 := by
  induction xs with
  | nil => exact hs
  | cons x xs ih =>
    rcases hs with a | ⟨u,_,e⟩
    · exact ih (fun y hy => h y (by simp [hy])) a
    · have := h x (by simp)
      omega

theorem gap_spec (xs : List ℕ) (b : ℕ) (sorted : xs.Pairwise (· ≤ ·)) :
    let z := gap xs b
    z.cost ≤ xs.length ∧ (∀ s < z.value, reachable xs b s) ∧
      ¬ reachable xs b z.value := by
  induction xs generalizing b with
  | nil => simp [reachable,makes,gap,Measured.pure,Nat.lt_succ_iff]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    rw [gap]
    split
    next h =>
      obtain ⟨c,a,n⟩ := ih (b+x) tail
      exact ⟨Nat.succ_le_succ c,fun s hs => (enlarge xs b x s h).mpr (a s hs),
        fun e => n ((enlarge xs b x _ h).mp e)⟩
    next h =>
      dsimp only
      have zero : ∀ ys, makes ys 0 := by
        intro ys
        induction ys with
        | nil => rfl
        | cons _ _ e => exact .inl e
      refine ⟨by simp, fun s hs => ⟨0,zero _,by omega,by simp; omega⟩,?_⟩
      rintro ⟨u,a,p,q⟩
      have := small _ _ (fun y hy => by
        rcases List.mem_cons.mp hy with rfl|m
        · omega
        · have := first y m
          omega) a
      omega

def missing (xs : List ℕ) := (mergeSort xs).bind fun ys => gap ys 0

theorem missing_spec (xs : List ℕ) :
    let z := missing xs
    z.cost ≤ sortBudget xs.length + xs.length ∧
    (∀ s < z.value, makes xs s) ∧ ¬ makes xs z.value := by
  obtain ⟨p,o⟩ := (mergeSort_spec xs).2
  obtain ⟨c,a,n⟩ := gap_spec _ 0 o
  rw [p.length_eq] at c
  have b : (mergeSort xs).cost ≤ sortBudget xs.length := by
    have := mergeSort_comparisons xs
    unfold sortBudget
    omega
  have eq : ∀ s, reachable (mergeSort xs).value 0 s ↔ makes xs s := by
    intro s
    rw [← perm p]
    exact ⟨fun ⟨u,m,le,ge⟩ => (show u=s by omega) ▸ m,fun m => ⟨s,m,le_rfl,by omega⟩⟩
  exact ⟨Nat.add_le_add b c,fun s h => (eq s).mp (a s h),fun h => n ((eq _).mpr h)⟩

end AlgorithmAnalysis.SubsetSum
