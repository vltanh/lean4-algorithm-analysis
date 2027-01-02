module
public import AlgorithmAnalysis.DynamicProgramming.Plates
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform draws and the sum of survival probabilities

A list of outcomes has one entry for each possible sequence of draws.
Equal outcomes retain their multiplicity. The expected number of draws
is the sum over t of the probability that food remains after t draws.
Bound the partial sums by the finite table value before summing the
first-step equation.
-/

@[expose] public section
namespace AlgorithmAnalysis.Plates
open Finset

def choices (n : ℕ) (s : State) :=
  List.replicate s.one s.eatOne ++ List.replicate s.two s.eatTwo ++
    List.replicate s.three s.eatThree ++ List.replicate (n-s.live) s

def draws (n : ℕ) (s : State) : ℕ → List State
  | 0 => [s]
  | t+1 => (choices n s).flatMap (fun u => draws n u t)

def unfinished (n : ℕ) (s : State) (t : ℕ) :=
  (draws n s t).countP (fun u => u.live != 0)

variable {s : State} {n : ℕ}

theorem sample_size (legal : s.live ≤ n) (t : ℕ) : (draws n s t).length = n^t := by
  induction t generalizing s with
  | zero => simp [draws]
  | succ t ih =>
    obtain ⟨x,y,z⟩ := live_next s
    simp only [draws,List.length_flatMap,choices,List.map_append,List.map_replicate,
      List.sum_append,List.sum_replicate,smul_eq_mul,ih (x.trans legal),ih (y.trans legal),
      ih (z.trans legal),ih legal]
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,show s.one+s.two+s.three = s.live from rfl,
      Nat.add_sub_of_le legal,pow_succ']

theorem count_succ (n : ℕ) (s : State) (t : ℕ) :
    unfinished n s (t+1) =
      s.one*unfinished n s.eatOne t + s.two*unfinished n s.eatTwo t +
      s.three*unfinished n s.eatThree t + (n-s.live)*unfinished n s t := by
  simp only [unfinished,draws,List.countP_flatMap,choices,List.map_append,List.map_replicate,
    List.sum_append,List.sum_replicate,smul_eq_mul,Function.comp_apply]

theorem done (n : ℕ) (h : s.live = 0) (t : ℕ) : unfinished n s t = 0 := by
  induction t with
  | zero => simp [unfinished,draws,h]
  | succ t ih =>
    unfold State.live at h
    simp [count_succ,show s.one = 0 by omega,show s.two = 0 by omega,
      show s.three = 0 by omega,ih]

noncomputable section

def survival (n : ℕ) (s : State) (t : ℕ) : ℝ := (unfinished n s t : ℝ) / (n : ℝ)^t

def mix (n : ℕ) (s : State) (a b c d : ℝ) :=
  ((s.one : ℝ)/n)*a + ((s.two : ℝ)/n)*b + ((s.three : ℝ)/n)*c +
    ((↑(n-s.live) : ℝ)/n)*d

theorem survival_start (n : ℕ) (h : s.live ≠ 0) : survival n s 0 = 1 := by
  simp [survival,unfinished,draws,h]

theorem finished (n : ℕ) (h : s.live = 0) (t : ℕ) : survival n s t = 0 := by
  simp [survival,done n h]

theorem survival_succ (n : ℕ) (s : State) (t : ℕ) :
    survival n s (t+1) = mix n s (survival n s.eatOne t) (survival n s.eatTwo t)
      (survival n s.eatThree t) (survival n s t) := by
  simp only [survival,count_succ,mix,Nat.cast_add,Nat.cast_mul,pow_succ,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem remove_loop (legal : s.live ≤ n) (h : s.live ≠ 0) (a b c d : ℝ) :
    d = 1 + mix n s a b c d ↔ d = (n+s.one*a+s.two*b+s.three*c)/s.live := by
  have l : (s.live : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have m : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold mix
  rw [Nat.cast_sub legal]
  field_simp
  constructor <;> intro e <;> linarith

theorem bellman (legal : s.live ≤ n) (h : s.live ≠ 0) :
    (time n s : ℝ) = 1 + mix n s (time n s.eatOne) (time n s.eatTwo)
      (time n s.eatThree) (time n s) := by
  rw [remove_loop legal h,time_eq n s,update,ite_eq_right h]
  push_cast
  rfl

theorem mix_mono (n : ℕ) (s : State) {a b c d e f g h : ℝ} (ae : a ≤ e) (bf : b ≤ f)
    (cg : c ≤ g) (dh : d ≤ h) : mix n s a b c d ≤ mix n s e f g h := by
  unfold mix
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ae (by positivity))
    (mul_le_mul_of_nonneg_left bf (by positivity))) (mul_le_mul_of_nonneg_left cg (by positivity)))
    (mul_le_mul_of_nonneg_left dh (by positivity))

theorem partial_bound (legal : s.live ≤ n) (t : ℕ) :
    (∑ i ∈ range t, survival n s i) ≤ (time n s : ℝ) := by
  induction t generalizing s with
  | zero =>
    rw [sum_range_zero]
    exact Rat.cast_nonneg.mpr (nonneg _ _)
  | succ t ih =>
    by_cases h : s.live = 0
    · simp only [finished n h,sum_const_zero]
      exact Rat.cast_nonneg.mpr (nonneg _ _)
    obtain ⟨x,y,z⟩ := live_next s
    have le := mix_mono n s (ih (x.trans legal)) (ih (y.trans legal))
      (ih (z.trans legal)) (ih legal)
    rw [sum_range_succ',survival_start n h,add_comm,bellman legal h]
    apply add_le_add_right
    simpa only [survival_succ,mix,sum_add_distrib,← Finset.mul_sum] using le

theorem survival_summable (legal : s.live ≤ n) : Summable (survival n s) :=
  summable_of_sum_range_le (fun t => by unfold survival; positivity) (partial_bound legal)

theorem tends_to_zero (legal : s.live ≤ n) :
    Filter.Tendsto (survival n s) Filter.atTop (nhds 0) :=
  (survival_summable legal).tendsto_atTop_zero

def expected (n : ℕ) (s : State) : ℝ := ∑' t, survival n s t

theorem expected_step (legal : s.live ≤ n) (h : s.live ≠ 0) :
    expected n s = 1 + mix n s (expected n s.eatOne) (expected n s.eatTwo)
      (expected n s.eatThree) (expected n s) := by
  obtain ⟨x,y,z⟩ := live_next s
  have a := survival_summable (x.trans legal)
  have b := survival_summable (y.trans legal)
  have c := survival_summable (z.trans legal)
  have d := survival_summable legal
  unfold expected
  conv => lhs; rw [d.tsum_eq_zero_add,survival_start n h]
  simp only [survival_succ,mix]
  rw [Summable.tsum_add (((a.mul_left _).add (b.mul_left _)).add (c.mul_left _)) (d.mul_left _),
    Summable.tsum_add ((a.mul_left _).add (b.mul_left _)) (c.mul_left _),
    Summable.tsum_add (a.mul_left _) (b.mul_left _),
    a.tsum_mul_left,b.tsum_mul_left,c.tsum_mul_left,d.tsum_mul_left]

theorem time_expected {s : State} (legal : s.live ≤ n) :
    (time n s : ℝ) = expected n s := by
  by_cases h : s.live = 0
  · simp [expected,finished n h,time_eq n s,update,h]
  obtain ⟨x,y,z⟩ := live_next s
  have a := (remove_loop legal h _ _ _ _).mp (bellman legal h)
  have b := (remove_loop legal h _ _ _ _).mp (expected_step legal h)
  rw [a,b,time_expected (x.trans legal),time_expected (y.trans legal),
    time_expected (z.trans legal)]
termination_by s.pieces
decreasing_by
  · exact (pieces_next h).1
  · exact (pieces_next h).2.1
  · exact (pieces_next h).2.2

theorem expected_spec (legal : s.live ≤ n) :
    HasSum (survival n s) ((solve n s).value : ℝ) ∧
      (solve n s).cost = (n+3).choose 3 := by
  obtain ⟨e,k⟩ := solve_spec n s legal
  rw [e,time_expected legal]
  exact ⟨(survival_summable legal).hasSum,k⟩

theorem survival_le_one (legal : s.live ≤ n) (t : ℕ) : survival n s t ≤ 1 := by
  by_cases e : s.live = 0
  · rw [finished n e]; exact zero_le_one
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have b : unfinished n s t ≤ n^t :=
    List.countP_le_length.trans_eq (sample_size legal t)
  rw [survival,div_le_one (pow_pos pos t)]
  exact_mod_cast b

theorem survival_anti (legal : s.live ≤ n) : Antitone (survival n s) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing s with
  | zero =>
    by_cases e : s.live = 0
    · rw [finished n e,finished n e]
    · rw [survival_start n e]
      exact survival_le_one legal _
  | succ t ih =>
    obtain ⟨x,y,z⟩ := live_next s
    conv => lhs; rw [survival_succ n s (t+1)]
    conv => rhs; rw [survival_succ n s t]
    exact mix_mono n s (ih (x.trans legal)) (ih (y.trans legal)) (ih (z.trans legal)) (ih legal)

def hit (n : ℕ) (s : State) : ℕ → ℝ
  | 0 => 1-survival n s 0
  | t+1 => survival n s t-survival n s (t+1)

theorem hit_nonneg (legal : s.live ≤ n) (t : ℕ) : 0 ≤ hit n s t := by
  cases t with
  | zero => exact sub_nonneg.mpr (survival_le_one legal _)
  | succ t => exact sub_nonneg.mpr (survival_anti legal (Nat.le_succ t))

theorem hit_tail (legal : s.live ≤ n) (i : ℕ) :
    HasSum (fun j => hit n s (j+(i+1))) (survival n s i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => hit_nonneg legal (j+(i+1))) _).mpr
  have eq (k : ℕ) :
      (∑ j ∈ range k, hit n s (j+(i+1))) = survival n s i - survival n s (k+i) := by
    have e := Finset.sum_range_sub' (fun j => survival n s (j+i)) k
    rw [Nat.zero_add] at e
    rw [← e]
    apply sum_congr rfl
    intro j _
    rw [← Nat.add_assoc,hit,show j+1+i=j+i+1 by omega]
  simp only [eq]
  simpa [Function.comp_def] using
    ((tends_to_zero legal).comp (Filter.tendsto_add_atTop_nat i)).const_sub (survival n s i)

theorem hit_total (legal : s.live ≤ n) : HasSum (hit n s) 1 := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa [hit] using hit_tail legal 0

def waiting (n : ℕ) (s : State) (i j : ℕ) := if i < j then hit n s j else 0

theorem waiting_row (legal : s.live ≤ n) (i : ℕ) :
    HasSum (waiting n s i) (survival n s i) := by
  have early : (∑ j ∈ range (i+1), waiting n s i j) = 0 := by
    refine Finset.sum_eq_zero (fun j mem => ?_)
    rw [mem_range] at mem
    rw [waiting,ite_eq_right (by omega)]
  apply (hasSum_nat_add_iff' (i+1)).mp
  rw [early,sub_zero]
  exact (hit_tail legal i).congr_fun (fun j => by rw [waiting,ite_eq_left (by omega)])

theorem waiting_column (n : ℕ) (s : State) (j : ℕ) :
    (∑' i, waiting n s i j) = j*hit n s j := by
  have finite : ∀ i ∉ range j, waiting n s i j = 0 := by
    intro i h
    rw [mem_range] at h
    exact ite_eq_right h
  rw [(hasSum_sum_of_ne_finset_zero finite).tsum_eq]
  calc
    _ = ∑ _ ∈ range j, hit n s j :=
      sum_congr rfl (fun i h => ite_eq_left (mem_range.mp h))
    _ = _ := by simp

/-- The mean of the distribution of the first finishing time. -/
theorem mean (legal : s.live ≤ n) :
    HasSum (fun j : ℕ => (j : ℝ)*hit n s j) ((solve n s).value : ℝ) := by
  have pos : 0 ≤ Function.uncurry (waiting n s) := by
    intro x
    change 0 ≤ waiting n s x.1 x.2
    unfold waiting
    split
    · exact hit_nonneg legal _
    · exact le_rfl
  have both : Summable (Function.uncurry (waiting n s)) := by
    rw [summable_prod_of_nonneg pos]
    refine ⟨fun i => (waiting_row legal i).summable,?_⟩
    simp only [Function.uncurry_apply_pair,(waiting_row legal _).tsum_eq]
    exact survival_summable legal
  have cols := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
    Function.uncurry (waiting n s) p.swap) (fun p => pos p.swap)).mp both.prod_symm
  have exchange := Summable.tsum_comm (f := waiting n s) both
  simp only [Function.uncurry_apply_pair,Prod.swap_prod_mk,waiting_column] at cols
  simp only [waiting_column,(waiting_row legal _).tsum_eq] at exchange
  rw [← (expected_spec legal).1.tsum_eq,← exchange]
  exact cols.2.hasSum

end
end AlgorithmAnalysis.Plates
