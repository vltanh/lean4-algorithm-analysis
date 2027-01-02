module
public import AlgorithmAnalysis.DataStructures.RangeSums

/-! Counting bounded compositions with a sliding sum of the previous row.
Every state uses a prefix addition. The left subtraction is omitted when
that endpoint is zero. Arithmetic is exact in the integers. -/
@[expose] public section
namespace AlgorithmAnalysis.Candies
open RangeSums Measured Finset

def ways : List ℕ → ℕ → ℤ
  | [],k => if k=0 then 1 else 0
  | b::bs,k => ∑ j ∈ range (min b k+1), ways bs (k-j)

theorem window (b : ℕ) (bs : List ℕ) (k : ℕ) :
    ways (b::bs) k = ∑ i ∈ Ico (k-b) (k+1), ways bs i := by
  rw [ways]
  refine sum_bij (fun j _ => k-j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j h
    rw [mem_range] at h
    rw [mem_Ico]
    omega
  · intro x a y d e
    simp only [mem_range] at a d
    omega
  · intro i h
    rw [mem_Ico] at h
    exact ⟨k-i,mem_range.mpr (by omega),by omega⟩

def slice (p : Array ℤ) (b k : ℕ) :=
  if k ≤ b then readArray p (k+1)
  else readArray p (k+1) - readArray p (k-b)

def next (a : Array ℤ) (b W : ℕ) : Measured Addition (Array ℤ) :=
  (scan (readArray a) (W+1)).bind fun p =>
    ⟨Array.ofFn (fun i : Fin (W+1) => slice p b i),W-b⟩

def Row (W : ℕ) (a : Array ℤ) (bs : List ℕ) :=
  ∀ k ≤ W, readArray a k = ways bs k

theorem row_spec {W : ℕ} {a : Array ℤ} {bs : List ℕ} (ok : Row W a bs) (b : ℕ) :
    Row W (next a b W).value (b::bs) ∧ (next a b W).cost = W+1+(W-b) := by
  obtain ⟨p,c⟩ := scan_spec (readArray a) (W+1)
  simp only [next,Measured.bind,c]
  refine ⟨fun k le => ?_,trivial⟩
  rw [window]
  have same : (∑ i ∈ Ico (k-b) (k+1), ways bs i) =
      ∑ i ∈ Ico (k-b) (k+1), readArray a i := by
    apply sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    exact (ok _ (by omega)).symm
  rw [same,sum_Ico_eq_sub _ (by omega)]
  have read (f : Fin (W+1) → ℤ) :
      readArray (Array.ofFn f) k = f ⟨k,Nat.lt_succ_of_le le⟩ := by
    simp [readArray,Nat.lt_succ_of_le le]
  rw [read]
  dsimp only [slice]
  rw [p.2 (k+1) (by omega),p.2 (k-b) (by omega)]
  split
  next h => simp [Nat.sub_eq_zero_of_le h]
  next => rfl

def table (W : ℕ) : List ℕ → Measured Addition (Array ℤ)
  | [] => .pure #[1]
  | b::bs => (table W bs).bind (fun a => next a b W)

theorem table_spec (W : ℕ) (bs : List ℕ) :
    let z := table W bs
    Row W z.value bs ∧ z.cost = bs.length*(W+1) + (bs.map (W-·)).sum ∧
      z.cost ≤ bs.length*(2*W+1) := by
  induction bs with
  | nil =>
    refine ⟨fun k le => ?_,by simp [table,Measured.pure],by simp [table,Measured.pure]⟩
    cases k <;> simp [table,Measured.pure,readArray,ways]
  | cons b bs ih =>
    obtain ⟨ok,c,d⟩ := ih
    obtain ⟨o,e⟩ := row_spec ok b
    simp only [table,Measured.bind,e,List.length_cons,Nat.succ_mul bs.length,List.map_cons,List.sum_cons]
    exact ⟨o,by omega,by omega⟩

def count (W : ℕ) (bs : List ℕ) := (table W bs).map (fun a => readArray a W)

theorem count_spec (W : ℕ) (bs : List ℕ) :
    (count W bs).value = ways bs W ∧
    (count W bs).cost = bs.length*(W+1) + (bs.map (W-·)).sum :=
  ⟨(table_spec W bs).1 W le_rfl,(table_spec W bs).2.1⟩

theorem subtractions (W b : ℕ) :
    ((range (W+1)).filter fun i => b < i).card = W-b := by
  have eq : ((range (W+1)).filter fun i => b < i) = Ico (b+1) (W+1) := by
    ext i
    simp
    omega
  rw [eq,Nat.card_Ico]
  omega

theorem sharp (W n : ℕ) :
    (count W (List.replicate n 0)).cost = n*(2*W+1) := by
  rw [(count_spec _ _).2,List.length_replicate,List.map_replicate,List.sum_replicate_nat]
  rw [← Nat.mul_add]
  congr 1
  omega

/-- Reduce each finished row before it becomes the source of the next scan. -/
def modular (M : ℤ) (W : ℕ) : List ℕ → Measured Addition (Array ℤ)
  | [] => .pure #[1 % M]
  | b::bs => (modular M W bs).bind fun a => (next a b W).map (fun v => v.map (· % M))

theorem modular_spec (M : ℤ) (W : ℕ) (bs : List ℕ) :
    let z := modular M W bs
    (∀ k ≤ W, readArray z.value k = ways bs k % M) ∧
      z.cost = bs.length*(W+1) + (bs.map (W-·)).sum := by
  induction bs with
  | nil =>
    refine ⟨fun k _ => ?_,by simp [modular,Measured.pure]⟩
    cases k <;> simp [modular,Measured.pure,readArray,ways]
  | cons b bs ih =>
    obtain ⟨ok,c⟩ := ih
    let a := (modular M W bs).value
    obtain ⟨p,d⟩ := scan_spec (readArray a) (W+1)
    change (∀ k ≤ W, readArray ((next a b W).value.map (· % M)) k = ways (b::bs) k % M)
      ∧ (modular M W bs).cost + (next a b W).cost = _
    constructor
    · intro k le
      have read (f : Fin (W+1) → ℤ) :
          readArray ((Array.ofFn f).map (· % M)) k = f ⟨k,Nat.lt_succ_of_le le⟩ % M := by
        simp [readArray,Nat.lt_succ_of_le le]
      rw [window,sum_int_mod]
      have eq : (∑ i ∈ Ico (k-b) (k+1), ways bs i % M) =
          ∑ i ∈ Ico (k-b) (k+1), readArray a i := by
        apply sum_congr rfl
        intro i hi
        rw [mem_Ico] at hi
        exact (ok _ (by omega)).symm
      rw [eq,sum_Ico_eq_sub _ (by omega)]
      simp only [next,Measured.bind,read,slice]
      rw [p.2 (k+1) (by omega),p.2 (k-b) (by omega)]
      split
      next h => simp [Nat.sub_eq_zero_of_le h]
      next => rfl
    · simp only [next,Measured.bind,d,c,List.length_cons,Nat.succ_mul bs.length,
        List.map_cons,List.sum_cons]
      omega

end AlgorithmAnalysis.Candies
