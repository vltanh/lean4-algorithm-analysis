module
public import AlgorithmAnalysis.Core.Cost
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find

/-!
# Floyd's cycle finder

The first repeated value of the orbit determines its stem and period.
Each phase has explicit fuel. The cost counts applications of the successor
map, excluding equality tests and arithmetic on indices.
-/

@[expose] public section
namespace AlgorithmAnalysis.Cycle
variable {α : Type} [DecidableEq α] (f : α → α)
open Function

inductive Event | successor

def chase : ℕ → α → α → Measured Event (ℕ × α)
  | 0, x, _ => .pure (0,x)
  | k+1, x, y =>
    (Measured.mk (f x,f (f y)) 3).bind fun (a,b) =>
      if a = b then .pure (1,a)
      else (chase k a b).map fun z => (z.1+1,z.2)

def enter : ℕ → α → α → Measured Event (ℕ × α)
  | 0, x, _ => .pure (0,x)
  | k+1, x, y =>
    if x = y then .pure (0,x)
    else (Measured.mk (f x,f y) 2).bind fun (a,b) =>
      (enter k a b).map fun z => (z.1+1,z.2)

def lap (root : α) : ℕ → α → Measured Event ℕ
  | 0, _ => .pure 0
  | k+1, x =>
    (Measured.mk (f x) 1).bind fun y =>
      if y = root then .pure 1
      else (lap root k y).map (· + 1)

structure Info (α : Type) where
  meeting : ℕ
  stem : ℕ
  period : ℕ
  entry : α
  deriving Repr

def detect (n : ℕ) (x : α) :=
  (chase f n x x).bind fun (k,z) =>
    (enter f n x z).bind fun (m,y) =>
      (lap f y n y).map fun t => (⟨k,m,t,y⟩ : Info α)

def Orbit (x : α) (m t : ℕ) :=
  0 < t ∧ f^[m] x = f^[m+t] x ∧
    ∀ i j, i < j → j < m+t → f^[i] x ≠ f^[j] x

section Periodicity
omit [DecidableEq α]

private theorem repeat_of_dvd {x : α} {m t : ℕ} (ok : Orbit f x m t)
    {i j : ℕ} (mi : m ≤ i) (ij : i ≤ j) (d : t ∣ j-i) : f^[i] x = f^[j] x := by
  have fixed : f^[t] (f^[i] x) = f^[i] x := by
    rw [← iterate_add_apply, show t+i = i-m + (m+t) by omega, iterate_add_apply,
      ← ok.2.1, ← iterate_add_apply, Nat.sub_add_cancel mi]
  obtain ⟨q, eq⟩ := d
  rw [show j = t*q + i by omega, iterate_add_apply, iterate_mul, iterate_fixed fixed]

private theorem representative {x : α} {m t : ℕ} (ok : Orbit f x m t) (i : ℕ) :
    ∃ r < m+t, r ≤ i ∧ (r < i → m ≤ r) ∧ t ∣ i-r ∧ f^[r] x = f^[i] x := by
  by_cases early : i < m
  · exact ⟨i, by omega, le_rfl, by omega, by simp, rfl⟩
  have below := Nat.mod_lt (i-m) ok.1
  have le := Nat.mod_le (i-m) t
  have div : t ∣ i-(m+(i-m)%t) := by rw [← Nat.sub_sub]; exact Nat.dvd_sub_mod _
  exact ⟨m+(i-m)%t, by omega, by omega, by omega, div,
    repeat_of_dvd f ok (by omega) (by omega) div⟩

end Periodicity

theorem repeat_iff {α : Type} [DecidableEq α] (f : α → α) {x : α} {m t : ℕ}
    (ok : Orbit f x m t) {i j : ℕ} (lt : i < j) :
    f^[i] x = f^[j] x ↔ m ≤ i ∧ t ∣ j-i := by
  refine ⟨?_, fun h => repeat_of_dvd f ok h.1 lt.le h.2⟩
  intro eq
  obtain ⟨a, ha, ai, _, da, ea⟩ := representative f ok i
  obtain ⟨b, hb, _, stem, db, eb⟩ := representative f ok j
  have ab := ea.trans (eq.trans eb.symm)
  have same : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (ok.2.2 a b h hb ab).elim
    · exact h
    exact (ok.2.2 b a h ha ab.symm).elim
  subst b
  refine ⟨(stem (by omega)).trans ai, ?_⟩
  rw [show j-i = (j-a) - (i-a) by omega]
  exact Nat.dvd_sub db da

private theorem chase_until (x : α) (k : ℕ) (same : f^[k] x = f^[k+k] x)
    (first : ∀ i, 0 < i → i < k → f^[i] x ≠ f^[i+i] x)
    (n i : ℕ) (before : i < k) (enough : k ≤ i+n) :
    chase f n (f^[i] x) (f^[i+i] x) = ⟨(k-i, f^[k] x), 3*(k-i)⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have twice : f (f (f^[i+i] x)) = f^[i+1+(i+1)] x := by
      rw [← iterate_succ_apply' f (i+i), ← iterate_succ_apply' f (i+i).succ,
        show (i+i).succ.succ = i+1+(i+1) by omega]
    simp only [chase, Measured.bind, twice, ← iterate_succ_apply' f i x, Nat.succ_eq_add_one]
    by_cases hit : i+1 = k
    · rw [hit, ite_eq_left same, show k-i = 1 by omega]
      rfl
    · rw [ite_eq_right (first (i+1) (by omega) (by omega)), ih (i+1) (by omega) (by omega)]
      simp only [Measured.map, Measured.mk.injEq, Prod.mk.injEq, and_true]
      omega

private theorem enter_until (x : α) (m k : ℕ) (same : f^[m] x = f^[m+k] x)
    (first : ∀ i, i < m → f^[i] x ≠ f^[i+k] x)
    (n i : ℕ) (before : i ≤ m) (enough : m ≤ i+n) :
    enter f n (f^[i] x) (f^[i+k] x) = ⟨(m-i, f^[m] x), 2*(m-i)⟩ := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = m := by omega
    simp [enter, Measured.pure]
  | succ n ih =>
    rcases before.eq_or_lt with rfl | early
    · simp [enter, same, Measured.pure]
    · rw [enter, ite_eq_right (first _ early)]
      simp only [Measured.bind, ← iterate_succ_apply', show (i+k).succ = i+1+k by omega,
        ih (i+1) early (by omega), Measured.map, Measured.mk.injEq, Prod.mk.injEq, and_true]
      omega

private theorem lap_until (x : α) (m t : ℕ) (same : f^[m] x = f^[m+t] x)
    (first : ∀ i, 0 < i → i < t → f^[m] x ≠ f^[m+i] x)
    (n i : ℕ) (before : i < t) (enough : t ≤ i+n) :
    lap f (f^[m] x) n (f^[m+i] x) = ⟨t-i,t-i⟩ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [lap, Measured.bind, ← iterate_succ_apply', show (m+i).succ = m+(i+1) by omega]
    by_cases hit : i+1 = t
    · rw [hit, ite_eq_left same.symm, show t-i = 1 by omega]
      rfl
    · rw [ite_eq_right (Ne.symm (first (i+1) (by omega) (by omega))),
        ih (i+1) (by omega) (by omega)]
      simp only [Measured.map, Measured.mk.injEq]
      omega

private theorem first_multiple {m t : ℕ} (pos : 0 < t) :
    ∃ k, 0 < k ∧ m ≤ k ∧ t ∣ k ∧ k ≤ m+t ∧
      ∀ j, 0 < j → m ≤ j → t ∣ j → k ≤ j := by
  have ex : ∃ k, 0 < k ∧ m ≤ k ∧ t ∣ k := by
    have le := Nat.mul_le_mul_right (m+1) pos
    rw [Nat.one_mul] at le
    exact ⟨t*(m+1), by omega, by omega, Nat.dvd_mul_right _ _⟩
  let k := Nat.find ex
  obtain ⟨positive, stem, div⟩ := Nat.find_spec ex
  have first : ∀ j, 0 < j → m ≤ j → t ∣ j → k ≤ j :=
    fun _ a b c => Nat.find_min' ex ⟨a,b,c⟩
  refine ⟨k, positive, stem, div, ?_, first⟩
  by_contra far
  have := first (k-t) (by omega) (by omega) (Nat.dvd_sub div (Nat.dvd_refl t))
  omega

theorem detect_spec (n : ℕ) (x : α) (m t : ℕ) (ok : Orbit f x m t) (h : m+t ≤ n) :
    let z := detect f n x
    let k := z.value.meeting
    z.value.stem = m ∧ z.value.period = t ∧ z.value.entry = f^[m] x ∧
      0 < k ∧ m ≤ k ∧ t ∣ k ∧
      (∀ j, 0 < j → m ≤ j → t ∣ j → k ≤ j) ∧ z.cost = 3*k + 2*m + t := by
  obtain ⟨k, pos, stem, div, bound, first⟩ := first_multiple (m := m) ok.1
  have meet (i : ℕ) (hi : 0 < i) : f^[i] x = f^[i+i] x ↔ m ≤ i ∧ t ∣ i := by
    rw [repeat_iff f ok (by omega), Nat.add_sub_cancel]
  have ch : chase f n x x = ⟨(k, f^[k] x), 3*k⟩ := by
    have earlier : ∀ i, 0 < i → i < k → f^[i] x ≠ f^[i+i] x := by
      intro i hi lt eq
      obtain ⟨a,b⟩ := (meet i hi).mp eq
      exact Nat.not_le_of_lt lt (first i hi a b)
    simpa using chase_until f x k ((meet k pos).mpr ⟨stem,div⟩) earlier n 0 pos (by omega)
  have en : enter f n x (f^[k] x) = ⟨(m, f^[m] x), 2*m⟩ := by
    have same := repeat_of_dvd f ok (i := m) (j := m+k) le_rfl (by omega) (by simpa using div)
    have earlier : ∀ i, i < m → f^[i] x ≠ f^[i+k] x :=
      fun i lt e => Nat.not_le_of_lt lt ((repeat_iff f ok (by omega : i < i+k)).mp e).1
    simpa using enter_until f x m k same earlier n 0 (by omega) (by omega)
  have lp : lap f (f^[m] x) n (f^[m] x) = ⟨t,t⟩ := by
    have earlier : ∀ i, 0 < i → i < t → f^[m] x ≠ f^[m+i] x :=
      fun _ hi lt => ok.2.2 _ _ (by omega) (by omega)
    simpa using lap_until f x m t ok.2.1 earlier n 0 ok.1 (by omega)
  simp only [detect, Measured.bind, Measured.map, ch, en, lp]
  exact ⟨trivial, trivial, trivial, pos, stem, div, first, (Nat.add_assoc _ _ _).symm⟩

/-- A start on the cycle takes a full lap to reach the first meeting.
For a nonempty stem the meeting occurs strictly before the first repeat. -/
theorem meeting_time (n : ℕ) (x : α) (m t : ℕ) (ok : Orbit f x m t) (h : m+t ≤ n) :
    let k := (detect f n x).value.meeting
    (m = 0 → k = t) ∧ (0 < m → m ≤ k ∧ k < m+t) := by
  obtain ⟨_, _, _, pos, stem, div, first, _⟩ := detect_spec f n x m t ok h
  have tp := ok.1
  constructor
  · intro eq
    have lower := Nat.le_of_dvd pos div
    have upper := first t tp (by omega) (Nat.dvd_refl _)
    omega
  · intro mp
    refine ⟨stem, ?_⟩
    let k := (detect f n x).value.meeting
    by_contra far
    have := first (k-t) (by omega) (by omega) (Nat.dvd_sub div (Nat.dvd_refl _))
    omega

theorem detect_cost_bound (n : ℕ) (x : α) (m t : ℕ) (ok : Orbit f x m t) (h : m+t ≤ n) :
    (m = 0 → (detect f n x).cost = 4*t) ∧
    (0 < m → (detect f n x).cost ≤ 5*(m+t)-4) := by
  obtain ⟨cycle, tail⟩ := meeting_time f n x m t ok h
  obtain ⟨_, _, _, _, _, _, _, cost⟩ := detect_spec f n x m t ok h
  have tp := ok.1
  omega

/-- At the crossover size four both a full cycle and a stem ending at a
fixed point attain the maximum. On either side only one shape does. -/
theorem detect_sharp_iff (n : ℕ) (x : α) (m t : ℕ) (ok : Orbit f x m t) (h : m+t ≤ n) :
    (detect f n x).cost = max (4*n) (5*n-4) ↔
      (m = 0 ∧ t = n ∧ n ≤ 4) ∨ (m+1 = n ∧ t = 1 ∧ 4 ≤ n) := by
  obtain ⟨cycle, tail⟩ := meeting_time f n x m t ok h
  obtain ⟨_, _, _, _, _, _, _, cost⟩ := detect_spec f n x m t ok h
  have tp := ok.1
  omega

variable [Fintype α]

def floyd (x : α) := detect f (Fintype.card α) x

/-- In a finite map the first repeat occurs by the cardinality of the domain. -/
theorem orbit_exists (x : α) :
    ∃ m t, Orbit f x m t ∧ m+t ≤ Fintype.card α := by
  have rep : ∃ j, j ≤ Fintype.card α ∧ ∃ i < j, f^[i] x = f^[j] x := by
    by_contra no
    apply Fintype.not_injective_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => f^[i.val] x) (by simp)
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (no ⟨j.val, by omega, i.val, h, eq⟩).elim
    · exact h
    exact (no ⟨i.val, by omega, j.val, h, eq.symm⟩).elim
  obtain ⟨bound, m, lt, same⟩ := Nat.find_spec rep
  refine ⟨m, Nat.find rep - m, ⟨by omega, ?_, ?_⟩, by omega⟩
  · rwa [Nat.add_sub_of_le lt.le]
  intro i j ij below eq
  exact Nat.find_min rep (by omega : j < Nat.find rep) ⟨by omega, i, ij, eq⟩

theorem floyd_spec (x : α) :
    let z := floyd f x
    let m := z.value.stem
    let t := z.value.period
    let n := Fintype.card α
    Orbit f x m t ∧ m+t ≤ n ∧ z.value.entry = f^[m] x ∧
      z.cost = 3*z.value.meeting + 2*m + t ∧ z.cost ≤ max (4*n) (5*n-4) := by
  obtain ⟨m, t, ok, h⟩ := orbit_exists f x
  obtain ⟨stem, period, entry, _, _, _, _, cost⟩ := detect_spec f _ x m t ok h
  obtain ⟨cycle, tail⟩ := detect_cost_bound f _ x m t ok h
  dsimp only [floyd]
  rw [stem, period]
  exact ⟨ok, h, entry, cost, by omega⟩

section Sharp
variable {n : ℕ}

/-- Visit the vertices in increasing order, then return to the chosen entry. -/
def lasso (entry i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val < n then ⟨i.val+1, by omega⟩ else entry

theorem lasso_orbit (entry : Fin (n+1)) :
    Orbit (lasso entry) 0 entry.val (n+1-entry.val) := by
  have line (i : ℕ) (h : i ≤ n) : ((lasso entry)^[i] 0).val = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      have e := ih (by omega)
      simp [lasso, e, show i < n by omega]
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_sub_of_le entry.isLt.le, iterate_succ_apply']
    have end_line : ¬ ((lasso entry)^[n] 0).val < n := by rw [line n le_rfl]; omega
    rw [show lasso entry ((lasso entry)^[n] 0) = entry by rw [lasso, dite_eq_right end_line]]
    exact Fin.ext (line _ (by omega))
  intro i j ij below eq
  have same := congrArg Fin.val eq
  rw [line i (by omega), line j (by omega)] at same
  omega

theorem cycle_cost (n : ℕ) :
    (floyd (lasso (0 : Fin (n+1))) 0).cost = 4*(n+1) := by
  have ok : Orbit (lasso (0 : Fin (n+1))) 0 0 (n+1) := by
    simpa using lasso_orbit (0 : Fin (n+1))
  unfold floyd
  rw [Fintype.card_fin]
  exact (detect_cost_bound _ _ _ _ _ ok (by omega)).1 rfl

theorem stem_cost (n : ℕ) :
    (floyd (lasso (Fin.last (n+1))) 0).cost = 5*(n+2)-4 := by
  have ok : Orbit (lasso (Fin.last (n+1))) 0 (n+1) 1 := by
    simpa using lasso_orbit (Fin.last (n+1))
  obtain ⟨_, _, _, _, lower, _, first, cost⟩ := detect_spec _ (n+2) _ _ _ ok (by omega)
  have upper := first (n+1) (by omega) le_rfl (Nat.one_dvd _)
  unfold floyd
  rw [Fintype.card_fin]
  change (detect (lasso (Fin.last (n+1))) (n+2) 0).cost = _
  omega

/-- The uniform bound is attained at each positive domain size. -/
theorem floyd_sharp (n : ℕ) :
    ∃ g : Fin (n+1) → Fin (n+1),
      (floyd g 0).cost = max (4*(n+1)) (5*(n+1)-4) := by
  by_cases short : 5*(n+1)-4 ≤ 4*(n+1)
  · exact ⟨lasso 0, (cycle_cost n).trans (max_eq_left short).symm⟩
  cases n with
  | zero => omega
  | succ n => exact ⟨lasso (Fin.last (n+1)), (stem_cost n).trans (max_eq_right (by omega)).symm⟩

end Sharp

end AlgorithmAnalysis.Cycle
