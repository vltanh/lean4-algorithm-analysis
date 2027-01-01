module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Linear probing in the stationary random-hashing limit.
One-slot reflection models ordinary probing. A block of 2x slots
has one artificial marker and 2x-1 remaining places. Two queues
bound physical placement and consumption of primitive markers. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Probing
open MeasureTheory Finset
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Q Z : Ω → ℝ} {δ v : ℝ}

def second (μ : Measure Ω) (Q : Ω → ℝ) := ∫ w, Q w ^ 2 ∂μ
def reflect (Q Z : Ω → ℝ) (w : Ω) := max 0 (Q w + Z w)

/-- Z is arrivals minus service. Only the first two moments and
the mixed moment implied by fresh arrivals are used. -/
structure Queue (μ : Measure Ω) (Q Z : Ω → ℝ) (δ v : ℝ) : Prop where
  q : Integrable Q μ
  z : Integrable Z μ
  sq : Integrable (fun w => Q w ^ 2) μ
  sz : Integrable (fun w => Z w ^ 2) μ
  mix : Integrable (fun w => Q w * Z w) μ
  inc : (∫ w, Z w ∂μ) = -δ
  fresh : (∫ w, Q w*Z w ∂μ) = -δ*(∫ w, Q w ∂μ)
  noise : second μ Z = v
  stable : second μ (reflect Q Z) = second μ Q
  first : (∫ w, reflect Q Z w ∂μ) = ∫ w, Q w ∂μ
  next : Integrable (reflect Q Z) μ
  next2 : Integrable (fun w => reflect Q Z w ^ 2) μ

theorem expansion (a : Integrable (fun w => Q w ^ 2) μ)
    (b : Integrable (fun w => Q w * Z w) μ) (c : Integrable (fun w => Z w ^ 2) μ) :
    Integrable (fun w => (Q w + Z w)^2) μ ∧
    second μ (fun w => Q w+Z w) = second μ Q + 2*(∫ w, Q w*Z w ∂μ) + second μ Z := by
  have e : (fun w => (Q w + Z w)^2) =
      fun w => Q w^2 + 2*(Q w*Z w) + Z w^2 := by ext; ring
  have d := b.const_mul (2:ℝ)
  unfold second
  rw [e]
  refine ⟨(a.add d).add c,?_⟩
  rw [integral_add (show Integrable (fun w => Q w^2 + 2*(Q w*Z w)) μ from a.add d) c,integral_add a d,integral_const_mul]

theorem backlog (h : Queue μ Q Z δ v) : 2*δ*(∫ w, Q w ∂μ) ≤ v := by
  obtain ⟨i,e⟩ := expansion h.sq h.mix h.sz
  have m : second μ (reflect Q Z) ≤ second μ (fun w => Q w+Z w) :=
    integral_mono h.next2 i (by
      intro w
      simp only [reflect]
      rcases le_total 0 (Q w+Z w) with z|z
      · rw [max_eq_right z]
      rw [max_eq_left z]
      simpa using sq_nonneg (Q w+Z w))
  rw [h.stable,e,h.fresh,h.noise] at m
  linarith

theorem slot (h : Queue μ Q Z δ v) (integer : ∀ w, Q w+Z w= -1 ∨ 0≤Q w+Z w) :
    2*δ*(∫ w, Q w ∂μ) = v-δ := by
  obtain ⟨i,e⟩ := expansion h.sq h.mix h.sz
  have y (w : Ω) : reflect Q Z w ^ 2 + reflect Q Z w = (Q w+Z w)^2 + (Q w+Z w) := by
    unfold reflect
    rcases integer w with z|z
    · rw [z]; norm_num
    rw [max_eq_right z]
  have m : (∫ w, reflect Q Z w ^ 2 + reflect Q Z w ∂μ) =
      ∫ w, (Q w+Z w)^2 + (Q w+Z w) ∂μ := by simp_rw [y]
  rw [integral_add h.next2 h.next,integral_add i (show Integrable (fun w => Q w+Z w) μ from h.q.add h.z),integral_add h.q h.z,
    h.first,h.inc] at m
  unfold second at e
  rw [e,h.fresh,show (∫ w, Z w ^ 2 ∂μ) = v from h.noise,
    show (∫ w, reflect Q Z w ^ 2 ∂μ) = _ from h.stable] at m
  unfold second at m
  linarith


abbrev Stream (Ω : Type) := ℕ → Ω → ℝ

def live (Q : Ω → ℝ) (w : Ω) : ℝ := if Q w = 0 then 0 else 1
def step (R A : Stream Ω) (i : ℕ) (w : Ω) := live (R i) w * (A i w - 1)
def reads (μ : Measure Ω) (R : Stream Ω) (n : ℕ) :=
  ∑ i ∈ range n, ∫ w, live (R i) w ∂μ

/-- Start with one extra unit and serve one slot at a time, stopping
on the first unused slot. The last three hypotheses are the mixed
moments of fresh arrivals with mean 1-δ, second centered-at-one
moment v, and state determined by previous arrivals. -/
structure Run (μ : Measure Ω) (Q : Ω → ℝ) (A R : Stream Ω) (δ v : ℝ) : Prop where
  start : R 0 = fun w => Q w + 1
  move : ∀ i, R (i+1) = fun w => R i w + step R A i w
  pos : ∀ i w, 0 ≤ R i w
  mean : ∀ i, Integrable (R i) μ
  sq : ∀ i, Integrable (fun w => R i w ^ 2) μ
  delta : ∀ i, Integrable (step R A i) μ
  mix : ∀ i, Integrable (fun w => R i w*step R A i w) μ
  sqd : ∀ i, Integrable (fun w => step R A i w ^ 2) μ
  inc : ∀ i, (∫ w, step R A i w ∂μ) = -δ*(∫ w, live (R i) w ∂μ)
  fresh : ∀ i, (∫ w, R i w*step R A i w ∂μ) = -δ*(∫ w, R i w ∂μ)
  noise : ∀ i, second μ (step R A i) = v*(∫ w, live (R i) w ∂μ)

variable {A R : Stream Ω} {n : ℕ}

theorem drift (g : Run μ Q A R δ v) (n : ℕ) :
    (∫ w, R n w ∂μ) + δ*reads μ R n = ∫ w, R 0 w ∂μ := by
  induction n with
  | zero => simp [reads]
  | succ n ih =>
    unfold reads at ih ⊢
    rw [g.move,sum_range_succ,integral_add (g.mean n) (g.delta n),g.inc]
    linarith

theorem energy (g : Run μ Q A R δ v) (n : ℕ) :
    second μ (R n) + 2*δ*(∑ i ∈ range n, ∫ w, R i w ∂μ) =
      second μ (R 0) + v*reads μ R n := by
  induction n with
  | zero => simp [reads]
  | succ n ih =>
    unfold reads at ih ⊢
    rw [g.move,sum_range_succ,sum_range_succ,
      (expansion (g.sq n) (g.mix n) (g.sqd n)).2,g.fresh,g.noise]
    linarith

theorem duration (g : Run μ Q A R δ v) (p : 0<δ) (e : 0≤v) :
    IsLUB (Set.range (reads μ R)) ((∫ w, R 0 w ∂μ)/δ) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    rw [le_div_iff₀ p]
    linarith [drift g n,show 0 ≤ ∫ w, R n w ∂μ from integral_nonneg (g.pos n)]
  intro b h
  by_contra! a
  let L := (∫ w, R 0 w ∂μ) - b*δ
  have l : 0<L := sub_pos.mpr ((lt_div_iff₀ p).mp a)
  obtain ⟨n,m⟩ := exists_nat_gt ((second μ (R 0)+v*b)/(2*δ*L))
  have z := (div_lt_iff₀ (by positivity : 0<2*δ*L)).mp m
  have t (i : ℕ) : L ≤ ∫ w, R i w ∂μ := by
    have u : reads μ R i ≤ b := h ⟨i,rfl⟩
    dsimp [L]
    linarith [drift g i,mul_le_mul_of_nonneg_right u p.le]
  have y := sum_le_sum (s:=range n) (fun i _ => t i)
  rw [sum_const,card_range,nsmul_eq_mul] at y
  have w : reads μ R n ≤ b := h ⟨n,rfl⟩
  have f : 0 ≤ second μ (R n) := integral_nonneg (fun _ => sq_nonneg _)
  linarith [energy g n,mul_le_mul_of_nonneg_left y (show 0≤2*δ by positivity),
    mul_le_mul_of_nonneg_left w e]

variable [IsProbabilityMeasure μ] {x : ℝ}
theorem initial (g : Run μ Q A R δ v) (q : Integrable Q μ) :
    (∫ w, R 0 w ∂μ) = (∫ w, Q w ∂μ)+1 := by
  rw [g.start,integral_add q (integrable_const _)]
  simp

theorem classical_cost (p : 1<x)
    (h : Queue μ Q Z (1/x) (1-1/x+(1/x)^2))
    (integer : ∀ w, Q w+Z w= -1 ∨ 0≤Q w+Z w)
    (g : Run μ Q A R (1/x) (1-1/x+(1/x)^2)) :
    IsLUB (Set.range (reads μ R)) ((1+x^2)/2) := by
  have a : 0<x := by linarith
  have d := slot h integer
  have u : 1/x ≤ 1 := (div_le_one a).mpr p.le
  have e := duration g (by positivity) (by linarith [sq_nonneg (1/x)])
  rw [initial g h.q] at e
  have z : ((∫ w, Q w ∂μ)+1)/(1/x) = (1+x^2)/2 := by
    field_simp at d ⊢
    linarith
  rwa [z] at e


/-- Pessimistically route every earlier insertion to a primitive marker.
A prefix of i consumed markers must have i distinct earlier claimants
in the carry and the blocks up to its last marker. -/
def dense (Q : Ω → ℝ) (A : Stream Ω) (w : Ω) (i : ℕ) :=
  ∀ j ≤ i, (j:ℝ) ≤ Q w + ∑ k ∈ range j, A k w

omit [IsProbabilityMeasure μ] in
theorem capacity {A R : Stream Ω} (g : Run μ Q A R δ v) {w : Ω} {i : ℕ}
    (h : dense Q A w i) :
    R i w = Q w + 1 + (∑ k∈range i, A k w) - i ∧ live (R i) w = 1 := by
  have a : R i w = Q w + 1 + (∑ k∈range i, A k w) - i := by
    induction i with
    | zero => simp [g.start]
    | succ j ih =>
      have l := ih (fun k a => h k (by omega))
      have z := h j (by omega)
      have u : live (R j) w = 1 := ite_eq_right (show R j w ≠ 0 by linarith)
      simp only [g.move,step,u,l,sum_range_succ,Nat.cast_succ]
      ring
  refine ⟨a,?_⟩
  have l := h i le_rfl
  exact ite_eq_right (show R i w ≠ 0 by linarith)

open scoped Classical
def inspected (Q : Ω → ℝ) (A C : Stream Ω) (n : ℕ) (w : Ω) :=
  ∑ i ∈ range n, if dense Q A w i then C i w else 0

def scan (P Q : Ω → ℝ) (A C : Stream Ω) (n : ℕ) (w : Ω) :=
  P w + inspected Q A C n w

variable {P Y : Ω → ℝ} {C : Stream Ω}

/-- A block charge may count the whole block and all arrivals,
including the artificial marker. Its conditional mean is at most
4x even when ordinary traffic and marker demand are correlated. -/
structure Blocks (μ : Measure Ω) (Q : Ω → ℝ) (A R C : Stream Ω) (x : ℝ) : Prop where
  charge : ∀ i w, 0 ≤ C i w
  finite : ∀ i, Integrable (fun w => if dense Q A w i then C i w else 0) μ
  mixed : ∀ i, Integrable (fun w => live (R i) w * C i w) μ
  fresh : ∀ i, (∫ w, live (R i) w * C i w ∂μ) ≤ 4*x*(∫ w, live (R i) w ∂μ)

omit [IsProbabilityMeasure μ] in
theorem block_bound (g : Run μ Q A R δ v) (b : Blocks μ Q A R C x) (n : ℕ) :
    Integrable (inspected Q A C n) μ ∧
    (∫ w, inspected Q A C n w ∂μ) ≤ 4*x*reads μ R n := by
  induction n with
  | zero =>
    have e : inspected Q A C 0 = fun _ => 0 := by ext; simp [inspected]
    rw [e]; simp [reads]
  | succ i ih =>
    let cost (w : Ω) := if dense Q A w i then C i w else 0
    have e : inspected Q A C (i+1) = fun w => inspected Q A C i w + cost w := by
      ext w
      exact sum_range_succ _ _
    have h : (∫ w, cost w ∂μ) ≤ 4*x*(∫ w, live (R i) w ∂μ) := by
      apply le_trans _ (b.fresh i)
      apply integral_mono (b.finite i) (b.mixed i)
      intro w
      dsimp only
      by_cases a : dense Q A w i
      · rw [ite_eq_left a,(capacity g a).2,one_mul]
      rw [ite_eq_right a]
      exact mul_nonneg (by unfold live; split <;> norm_num) (b.charge _ _)
    rw [e]
    refine ⟨ih.1.add (b.finite i),?_⟩
    rw [integral_add ih.1 (show Integrable cost μ from b.finite i),reads,sum_range_succ,mul_add]
    exact add_le_add ih.2 h

theorem graveyard (p : 1<x)
    (physical : Queue μ P Y (1/2) (2*x-3/4+(1/2)^2))
    (marker : Queue μ Q Z (1/2) (1/2+(1/2)^2))
    (integer : ∀ w, Q w+Z w= -1 ∨ 0≤Q w+Z w)
    (g : Run μ Q A R (1/2) (1/2+(1/2)^2))
    (b : Blocks μ Q A R C x) (n : ℕ) :
    (∫ w, scan P Q A C n w ∂μ) ≤ 12*x-1/2 := by
  have h := backlog physical
  have v := slot marker integer
  have e := (duration g (by norm_num) (by norm_num)).1 (show reads μ R n ∈ Set.range _ from ⟨n,rfl⟩)
  rw [initial g marker.q] at e
  obtain ⟨i,w⟩ := block_bound g b n
  unfold scan
  rw [integral_add physical.q i]
  nlinarith [mul_le_mul_of_nonneg_left (show reads μ R n ≤ 5/2 by linarith) (show 0≤x by linarith)]

theorem rebuild (x slots window c : ℕ) (w : slots=4*x*window) :
    2*x*(2*window) = slots ∧ c*slots = window*(4*c*x) ∧
      12*x*window + c*slots = (12+4*c)*x*window := by
  subst slots
  exact ⟨by ring,by ring,by ring⟩


/-- For every earlier block reached, each marker already spent has a
distinct claimant among the carry and earlier arrivals. Truncation
requires only the claimants for markers actually passed. -/
def claims (Q : Ω → ℝ) (A : Stream Ω) (w : Ω) (m : ℕ) :=
  ∀ j < m, ∃ (eligible : Finset ℕ) (owner : ℕ → ℕ),
    (eligible.card:ℝ) ≤ Q w + ∑ k∈range j, A k w ∧
    Set.MapsTo owner ↑(range j) ↑eligible ∧ Set.InjOn owner ↑(range j)

omit [MeasurableSpace Ω] in
theorem domination {w : Ω} {m : ℕ} (t : m ≤ n) (h : claims Q A w m)
    (pos : ∀ i, 0 ≤ C i w) :
    P w + (∑ i∈range m, C i w) ≤ scan P Q A C n w := by
  apply add_le_add le_rfl
  let V := fun i => if dense Q A w i then C i w else 0
  have e : ∀ i∈range m, C i w = V i := by
    intro i u
    apply Eq.symm
    apply ite_eq_left
    intro j z
    obtain ⟨S,f,d,a,b⟩ := h j (z.trans_lt (mem_range.mp u))
    apply le_trans _ d
    have r := card_le_card_of_injOn f a b
    rw [card_range] at r
    exact_mod_cast r
  rw [sum_congr rfl e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t)
  intro i _ _
  split
  · exact pos _
  exact le_rfl

theorem ordered_bound (p : 1<x)
    (physical : Queue μ P Y (1/2) (2*x-3/4+(1/2)^2))
    (marker : Queue μ Q Z (1/2) (1/2+(1/2)^2))
    (integer : ∀ w, Q w+Z w= -1 ∨ 0≤Q w+Z w)
    (g : Run μ Q A R (1/2) (1/2+(1/2)^2))
    (b : Blocks μ Q A R C x) (m : Ω → ℕ) (t : ∀ w, m w ≤ n)
    (h : ∀ w, claims Q A w (m w)) (cost : Ω → ℝ) (finite : Integrable cost μ)
    (account : ∀ w, cost w ≤ P w + ∑ i∈range (m w), C i w) :
    (∫ w, cost w ∂μ) ≤ 12*x-1/2 := by
  refine le_trans (integral_mono finite ?_ ?_) (graveyard p physical marker integer g b n)
  · exact physical.q.add (block_bound g b n).1
  exact fun w => (account w).trans (domination (t w) (h w) (fun i => b.charge i w))

end AlgorithmAnalysis.Probing
