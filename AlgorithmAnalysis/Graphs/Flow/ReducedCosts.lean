module
public import AlgorithmAnalysis.Graphs.EdgeArray
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Basic

/-!
# Dual prices for bounded integral flows

A vertex price contributes its value times the net outflow. This is constant
on flows with prescribed balances. Nonnegative residual costs after pricing
therefore certify the minimum original cost. Indicator prices give a cut
certificate when a requested balance is impossible.
-/
@[expose] public section
namespace AlgorithmAnalysis.MinCost
open Finset
variable {n m : ℕ}

structure Network (n m : ℕ) extends EdgeArray n m where
  cap : Fin m → ℕ

abbrev Flow (m : ℕ) := Fin m → ℤ
abbrev Price (n : ℕ) := Fin n → ℤ

/-- Forward arcs carry the tag `true`. Backward arcs cancel flow. -/
abbrev Arc (m : ℕ) := Fin m × Bool

def tail (G : Network n m) (a : Arc m) := if a.2 then G.x a.1 else G.y a.1
def head (G : Network n m) (a : Arc m) := if a.2 then G.y a.1 else G.x a.1

def live (G : Network n m) (f : Flow m) (a : Arc m) : Bool :=
  if a.2 then decide (f a.1 < (G.cap a.1 : ℤ)) else decide (0 < f a.1)

def slack (G : Network n m) (p : Price n) (a : Arc m) :=
  (if a.2 then G.w a.1 else -G.w a.1) + p (tail G a) - p (head G a)

def net (G : Network n m) (f : Flow m) (i : Fin n) :=
  ∑ e, ((if G.x e = i then f e else 0) - (if G.y e = i then f e else 0))

def value (G : Network n m) (f : Flow m) := ∑ e, f e * G.w e

def Bounded (G : Network n m) (f : Flow m) :=
  ∀ e, 0 ≤ f e ∧ f e ≤ G.cap e

def Dual (G : Network n m) (f : Flow m) (p : Price n) :=
  ∀ a, live G f a → 0 ≤ slack G p a

def Feasible (G : Network n m) (d : Fin n → ℤ) (f : Flow m) :=
  Bounded G f ∧ ∀ v, net G f v = d v

def Optimal (G : Network n m) (d : Fin n → ℤ) (f : Flow m) :=
  Feasible G d f ∧ ∀ g, Feasible G d g → value G f ≤ value G g

variable {G : Network n m} {d : Fin n → ℤ} {f g : Flow m} {p : Price n}

theorem net_zero (G : Network n m) (f : Flow m) : ∑ v, net G f v = 0 := by
  unfold net
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem parts (G : Network n m) (f : Flow m) (p : Price n) :
    ∑ e, f e * (p (G.x e) - p (G.y e)) = ∑ v, net G f v * p v := by
  conv =>
    rhs
    unfold net
    simp only [sum_mul]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem compare (w : Fin m → ℤ) (b : Bounded G g)
    (nonneg : ∀ e, live G f (e,true) → 0 ≤ w e)
    (nonpos : ∀ e, live G f (e,false) → w e ≤ 0) :
    ∑ e, f e * w e ≤ ∑ e, g e * w e := by
  apply sum_le_sum
  intro i _
  obtain hi | hi | hi := lt_trichotomy (f i) (g i)
  · exact mul_le_mul_of_nonneg_right hi.le (nonneg i (by
      simpa [live] using hi.trans_le (b i).2))
  · rw [hi]
  · exact mul_le_mul_of_nonpos_right hi.le (nonpos i (by
      simpa [live] using (b i).1.trans_lt hi))

theorem Dual.optimal (h : Dual G f p) (ok : Feasible G d f) : Optimal G d f := by
  refine ⟨ok, fun g bg => ?_⟩
  let w (e : Fin m) := G.w e + (p (G.x e) - p (G.y e))
  have eq (k : Flow m) (bk : Feasible G d k) :
      ∑ e, k e * w e = value G k + ∑ v, d v * p v := by
    simp_rw [w,mul_add]
    rw [sum_add_distrib,parts]
    simp [value,bk.2]
  have red : ∑ e, f e * w e ≤ ∑ e, g e * w e := by
    apply compare (G := G) w bg.1
    · intro i hi
      have hh := h _ hi
      simp [slack,tail,head] at hh
      unfold w
      omega
    · intro i hi
      have hh := h _ hi
      simp [slack,tail,head] at hh
      unfold w
      omega
  rw [eq f ok,eq g bg] at red
  exact le_of_add_le_add_right red

theorem obstruction (mark : Fin n → Bool)
    (more : ∃ i, mark i ∧ net G f i < d i)
    (low : ∀ i, mark i → net G f i ≤ d i)
    (closed : ∀ a, live G f a → mark (tail G a) → mark (head G a)) :
    ¬ ∃ g, Feasible G d g := by
  rintro ⟨g,bg⟩
  let q (i : Fin n) : ℤ := if mark i then -1 else 0
  have h : ∑ e, f e * (q (G.x e) - q (G.y e)) ≤
      ∑ e, g e * (q (G.x e) - q (G.y e)) := by
    apply compare (G := G) _ bg.1
    all_goals
      intro i hi
      have hh := closed _ hi
      simp [tail,head] at hh
      unfold q
      split_ifs <;> first | omega | grind
  rw [parts,parts] at h
  apply (not_lt.mpr h)
  apply sum_lt_sum
  · intro i _
    by_cases hi : mark i
    · simpa [q,hi,bg.2] using low _ hi
    · simp [q,hi]
  · obtain ⟨i,hi,lt⟩ := more
    exact ⟨i,mem_univ _,by simpa [q,hi,bg.2] using lt⟩

/-- Saturating every negative edge gives dual feasibility at price zero. -/
def start (G : Network n m) : Flow m := fun e => if G.w e < 0 then G.cap e else 0

theorem start_spec (G : Network n m) : Bounded G (start G) ∧ Dual G (start G) (fun _ => 0) := by
  constructor
  · intro i
    unfold start
    split <;> omega
  · rintro ⟨i,b⟩
    cases b <;> simp [live,start,slack] <;> split <;> omega

end AlgorithmAnalysis.MinCost
