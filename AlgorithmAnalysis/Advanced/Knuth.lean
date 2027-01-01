module
public import AlgorithmAnalysis.Advanced.QuickMean
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Knuth's optimization for the optimal binary search tree recurrence.
P is a nondecreasing prefix-weight function on half-open intervals.
Every minimum uses the leftmost minimizing root. Costs are rational.
The work measure counts candidate roots, with subproblems tabulated. -/

@[expose] public section
namespace AlgorithmAnalysis.Knuth
open Finset
noncomputable section

def First (i j : ℕ) (f : ℕ → ℚ) (k : ℕ) :=
  i ≤ k ∧ k < j ∧ (∀ r, i ≤ r → r < j → f k ≤ f r) ∧
    ∀ r, i ≤ r → r < k → f k < f r

theorem least (i j : ℕ) (f : ℕ → ℚ) (lt : i < j) : ∃ k, First i j f k := by
  classical
  let s := Ico i j
  obtain ⟨r,m,h⟩ := exists_min_image s f ⟨i,mem_Ico.mpr ⟨le_rfl,lt⟩⟩
  let t := s.filter (fun x => f x = f r)
  have ne : t.Nonempty := ⟨r,mem_filter.mpr ⟨m,rfl⟩⟩
  let k := t.min' ne
  obtain ⟨a,b⟩ := mem_filter.mp (min'_mem _ ne)
  obtain ⟨l,u⟩ := mem_Ico.mp a
  refine ⟨k,l,u,fun x hx hy => b.le.trans (h x (mem_Ico.mpr ⟨hx,hy⟩)),?_⟩
  intro x hx lt'
  have g := mem_Ico.mpr (show i ≤ x ∧ x < j by omega)
  refine lt_of_le_of_ne (b.le.trans (h x g)) ?_
  intro eq
  have z : k ≤ x := min'_le t x (mem_filter.mpr ⟨g,eq.symm.trans b⟩)
  omega

def pick (i j : ℕ) (f : ℕ → ℚ) := if h : i < j then (least i j f h).choose else i

theorem picks (i j : ℕ) (f : ℕ → ℚ) (lt : i < j) :
    First i j f (pick i j f) := by
  rw [pick,dite_eq_left lt]; exact (least i j f lt).choose_spec

variable (P : ℕ → ℚ)
def build (i j : ℕ) : ℚ × ℕ :=
  if i < j then
    let score := fun k => if _h : i ≤ k ∧ k < j then
      (build i k).1 + (build (k+1) j).1 else 0
    let k := pick i j score
    (P j-P i+score k,k)
  else (0,i)
termination_by j-i
decreasing_by all_goals omega

def c (i j : ℕ) := (build P i j).1
def root (i j : ℕ) := (build P i j).2
def cost (i j k : ℕ) := P j-P i + (c P i k + c P (k+1) j)

theorem base (i : ℕ) : c P i i = 0 := by rw [c,build]; simp

theorem rule {i j : ℕ} (lt : i < j) :
    First i j (cost P i j) (root P i j) ∧ c P i j = cost P i j (root P i j) := by
  let f (k : ℕ) := if i ≤ k ∧ k < j then c P i k + c P (k+1) j else 0
  let k := pick i j f
  obtain ⟨a,b,g,s⟩ := picks i j f lt
  have r : root P i j = k ∧ c P i j = P j-P i + f k := by
    unfold root c
    rw [build,ite_eq_left lt]
    exact ⟨rfl,rfl⟩
  have e (l : ℕ) (lo : i ≤ l) (hi : l < j) : cost P i j l = P j-P i + f l := by
    simp [cost,f,lo,hi]
  rw [r.1,r.2]
  refine ⟨⟨a,b,?_,?_⟩,(e k a b).symm⟩
  · intro l lo hi
    rw [e k a b,e l lo hi]
    exact add_le_add_right (g _ lo hi) _
  · intro l lo hi
    rw [e k a b,e l lo (hi.trans b)]
    exact add_lt_add_right (s _ lo hi) _

theorem try_root {i j k : ℕ} (a : i ≤ k) (b : k < j) :
    c P i j ≤ P j-P i + (c P i k + c P (k+1) j) := by
  obtain ⟨h,e⟩ := rule P (a.trans_lt b)
  rw [e]
  exact h.2.2.1 k a b

theorem split (pos : Monotone P) (a b d : ℕ) (ab : a ≤ b) (bd : b ≤ d) :
    c P a b + c P b d ≤ c P a d := by
  by_cases eq : a = d
  · have e : a = b := by omega
    subst b; subst d; simp [base]
  let r := root P a d
  obtain ⟨⟨lo,hi,_⟩,w⟩ := rule P (show a < d by omega)
  change a ≤ r at lo
  change r < d at hi
  change c P a d = P d-P a+(c P a r+c P (r+1) d) at w
  by_cases l : r < b
  · have ih := split pos (r+1) b d l bd
    linarith [try_root P lo l,pos bd]
  · have ih := split pos a b r ab (by omega)
    linarith [try_root P (show b ≤ r by omega) hi,pos ab]
termination_by d-a
decreasing_by all_goals omega

theorem quadrangle (pos : Monotone P) (a b j d : ℕ)
    (ab : a ≤ b) (bj : b ≤ j) (jd : j ≤ d) :
    c P a j + c P b d ≤ c P a d + c P b j := by
  by_cases eq : b = j
  · subst j; simpa [base] using split P pos a b d ab jd
  let r := root P a d
  let s := root P b j
  obtain ⟨⟨lo,hi,_⟩,w⟩ := rule P (show a < d by omega)
  obtain ⟨⟨x,y,_⟩,v⟩ := rule P (show b < j by omega)
  change a ≤ r at lo
  change r < d at hi
  change b ≤ s at x
  change s < j at y
  change c P a d = P d-P a+(c P a r+c P (r+1) d) at w
  change c P b j = P j-P b+(c P b s+c P (s+1) j) at v
  by_cases l : r ≤ s
  · have ih := quadrangle pos (r+1) (s+1) j d (by omega) y jd
    linarith [try_root P lo (l.trans_lt y),try_root P x (y.trans_le jd)]
  · have ih := quadrangle pos a b s r ab x (by omega)
    linarith [try_root P (ab.trans x) y,try_root P (show b ≤ r by omega) hi]
termination_by d-a
decreasing_by all_goals omega


theorem right (pos : Monotone P) {a j d : ℕ} (aj : a < j) (jd : j ≤ d) :
    root P a j ≤ root P a d := by
  obtain ⟨⟨l,u,_,first⟩,_⟩ := rule P aj
  obtain ⟨⟨x,_,best,_⟩,_⟩ := rule P (aj.trans_le jd)
  by_contra! e
  have q := quadrangle P pos (root P a d+1) (root P a j+1) j d (by omega) u jd
  have h := first _ x e
  have g := best _ l (u.trans_le jd)
  unfold cost at h g
  linarith

theorem left (pos : Monotone P) {a b d : ℕ} (ab : a ≤ b) (bd : b < d) :
    root P a d ≤ root P b d := by
  obtain ⟨⟨_,u,_,first⟩,_⟩ := rule P (ab.trans_lt bd)
  obtain ⟨⟨x,_,best,_⟩,_⟩ := rule P bd
  by_contra! e
  have q := quadrangle P pos a b (root P b d) (root P a d) ab x e.le
  have h := first _ (ab.trans x) e
  have g := best _ (x.trans e.le) u
  unfold cost at h g
  linarith

def lo (i d : ℕ) := root P i (i+d+1)
def hi (i d : ℕ) := root P (i+1) (i+d+2)

theorem bounds (pos : Monotone P) (i d : ℕ) :
    i ≤ lo P i d ∧ lo P i d ≤ root P i (i+d+2) ∧
    root P i (i+d+2) ≤ hi P i d ∧ hi P i d < i+d+2 :=
  ⟨(rule P (show i < i+d+1 by omega)).1.1,
    right P pos (by omega) (by omega),left P pos (by omega) (by omega),
    (rule P (show i+1 < i+d+2 by omega)).1.2.1⟩

def narrowed (i d : ℕ) := pick (lo P i d) (hi P i d + 1) (cost P i (i+d+2))

/-- Searching the smaller tabulated interval returns exactly the
same root, including equal-cost ties, as searching all candidates. -/
theorem optimal (pos : Monotone P) (i d : ℕ) :
    narrowed P i d = root P i (i+d+2) ∧
    cost P i (i+d+2) (narrowed P i d) = c P i (i+d+2) := by
  obtain ⟨a,b,e,g⟩ := bounds P pos i d
  obtain ⟨l,u,m,t⟩ := picks (lo P i d) (hi P i d+1) (cost P i (i+d+2)) (by omega)
  obtain ⟨⟨q,z,k,r⟩,eq⟩ := rule P (show i < i+d+2 by omega)
  have w : narrowed P i d = root P i (i+d+2) := by
    unfold narrowed
    apply le_antisymm
    · by_contra! lt
      exact (t _ b lt).not_ge (k _ (a.trans l) (by omega))
    · by_contra! lt
      exact (r _ (a.trans l) lt).not_ge (m _ b (by omega))
  exact ⟨w,by rw [w,eq]⟩

def band (d t : ℕ) := ∑ i ∈ range t, (hi P i d+1-lo P i d)

theorem telescope (pos : Monotone P) (d t : ℕ) :
    band P d t + lo P 0 d = t + lo P t d := by
  induction t with
  | zero => simp [band]
  | succ t ih =>
    have eq : hi P t d = lo P (t+1) d := by
      unfold hi lo
      rw [show t+1+d+1=t+d+2 by omega]
    obtain ⟨_,a,b,_⟩ := bounds P pos t d
    unfold band at *
    rw [sum_range_succ]
    omega

/-- One trial for each singleton, then all lengths from two to n. -/
def trials (n : ℕ) := n + ∑ d ∈ range (n-1), band P d (n-1-d)

theorem quadratic (pos : Monotone P) (n : ℕ) : 2*trials P n + 3*n ≤ 3*n*n + 2 := by
  let m := n-1
  have h (d : ℕ) (hd : d ∈ range m) : band P d (m-d) + d ≤ 2*m := by
    have e := telescope P pos d (m-d)
    have lt := mem_range.mp hd
    have p := (rule P (show m-d < m-d+d+1 by omega)).1.2.1
    unfold lo at e
    omega
  have sum := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at sum
  have idsum (t : ℕ) : 2*(∑ i ∈ range t, i) + t = t*t := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ]; nlinarith
  have id := idsum m
  change 2*(n + ∑ d ∈ range m, band P d (m-d)) + 3*n ≤ _
  by_cases e : n = 0
  · subst n; simp [m]
  · have rel : n = m+1 := by omega
    nlinarith

end
end AlgorithmAnalysis.Knuth
