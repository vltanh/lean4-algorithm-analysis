module
public import AlgorithmAnalysis.Advanced.LatticeArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal ray parity on a triangle

A crossing is strictly to the right of the point. Include the lower
endpoint and exclude the upper one. This convention makes the test
well defined even on an internal diagonal of a triangulation.
-/

@[expose] public section
namespace AlgorithmAnalysis.HorizontalRay
open Taxicab AlgorithmAnalysis.Lattice
variable {a b c p : Point} {es fs : List Edge}

def crosses (p : Point) (e : Edge) : Bool :=
  let a := e.1
  let b := e.2
  let d := triangle a b p
  decide ((a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < d) ∨
          (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ d < 0))

/-- A point of the directed segment strictly to the right at height
`p.2`, with parameter in the half-open unit interval. -/
def Intercepts (a b p : Point) : Prop :=
  a.2 < b.2 ∧ ∃ m r : ℤ, 0 < m ∧ 0 ≤ r ∧ r < m ∧
    m*(p.2-a.2) = r*(b.2-a.2) ∧ m*(p.1-a.1) < r*(b.1-a.1)

theorem intercept : Intercepts a b p ↔ a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < triangle a b p := by
  constructor
  · rintro ⟨up,m,r,hm,lo,hi,h,v⟩
    have dy : 0 < b.2-a.2 := by omega
    refine ⟨?_,?_,?_⟩
    · apply le_of_mul_le_mul_left _ hm
      linarith [mul_nonneg lo dy.le]
    · apply lt_of_mul_lt_mul_left _ hm.le
      linarith [mul_lt_mul_of_pos_right hi dy]
    · apply lt_of_mul_lt_mul_left _ hm.le
      have lt := mul_lt_mul_of_pos_left v dy
      rw [triangle, mul_zero, mul_sub, mul_left_comm, h, mul_left_comm m]
      linarith
  · rintro ⟨lo,hi,area⟩
    rw [triangle] at area
    exact ⟨by omega,b.2-a.2,p.2-a.2,by omega,by omega,by omega,mul_comm _ _,by linarith⟩

theorem crosses_iff : crosses p (a,b) = true ↔ Intercepts a b p ∨ Intercepts b a p := by
  simp only [crosses, decide_eq_true_eq, intercept, turn b a p]
  omega

theorem reverse_crosses (a b p : Point) : crosses p (b,a) = crosses p (a,b) := by
  rw [Bool.eq_iff_iff, crosses_iff, crosses_iff, or_comm]

theorem rising (lo : a.2 ≤ p.2) (hi : p.2 < b.2) :
    crosses p (a,b) = decide (0 < triangle a b p) := by
  apply decide_eq_decide.mpr
  dsimp only; omega

theorem falling (lo : b.2 ≤ p.2) (hi : p.2 < a.2) :
    crosses p (a,b) = decide (triangle a b p < 0) := by
  rw [reverse_crosses b a p, rising lo hi, decide_eq_decide, turn b a p]
  omega

theorem same (eq : a.2 ≤ p.2 ↔ b.2 ≤ p.2) : crosses p (a,b) = false := by
  apply decide_eq_false
  dsimp only; omega

def ray (p : Point) (es : List Edge) :=
  es.foldr (fun e acc => crosses p e ^^ acc) false

@[simp] theorem ray_cons (p : Point) (e : Edge) (es : List Edge) :
    ray p (e::es) = (crosses p e ^^ ray p es) := rfl

theorem ray_append (p : Point) (es fs : List Edge) :
    ray p (es++fs) = (ray p es ^^ ray p fs) := by
  induction es with
  | nil => simp [ray]
  | cons _ _ ih => rw [List.cons_append, ray_cons, ray_cons, ih, Bool.xor_assoc]

theorem ray_perm (h : es.Perm fs) (p : Point) : ray p es = ray p fs := by
  apply h.foldr_eq'
  intro x _ y _ z
  rw [← Bool.xor_assoc, Bool.xor_comm (crosses p y), Bool.xor_assoc]

theorem cancel_diagonal (a b p : Point) (l r : List Edge) :
    ray p (l++r) = (ray p ((a,b)::l) ^^ ray p ((b,a)::r)) := by
  rw [ray_append, ray_cons, ray_cons, reverse_crosses a b p]
  cases crosses p (a,b) <;> cases ray p l <;> cases ray p r <;> rfl

def tie (a b : Point) : Prop := b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)

theorem flip (ne : a ≠ b) : tie a b ↔ ¬tie b a := by
  have neq : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_cases e : a.1 = b.1
    · exact .inr fun h => ne (Prod.ext e h)
    · exact .inl e
  unfold tie
  omega

def Left (a b p : Point) : Prop :=
  0 < triangle a b p ∨ (triangle a b p = 0 ∧ tie a b)

def Test (a b c p : Point) : Prop :=
  ray p [(a,b),(b,c),(c,a)] = true ↔ Left a b p ∧ Left b c p ∧ Left c a p

theorem cycle_test (h : Test b c a p) : Test a b c p := by
  simp only [Test, ray, List.foldr_cons, List.foldr_nil, Bool.xor_false] at h ⊢
  rw [Bool.xor_comm, Bool.xor_assoc,h]
  tauto

theorem heights (a b c p : Point) (t : ℤ) :
    triangle a b c * (p.2-t) =
      triangle b c p * (a.2-t) + triangle c a p * (b.2-t) + triangle a b p * (c.2-t) := by
  unfold triangle
  ring

theorem aligned (a b c p : Point) :
    triangle b c p * (a.2-p.2) + triangle c a p * (b.2-p.2) +
      triangle a b p * (c.2-p.2) = 0 := by
  simpa using (heights a b c p p.2).symm

theorem parity (u v : ℤ) :
    (decide (0 < u) ^^ decide (v < 0)) = true ↔ (0 < u ↔ 0 ≤ v) := by
  by_cases a : 0 < u <;> by_cases b : v < 0 <;> simp [a,b]
  omega

theorem missing_low (h : 0 < triangle a b c) (ha : a.2 ≤ p.2)
    (hb : p.2 < b.2) (hc : c.2 ≤ p.2)
    (u : 0 < triangle a b p) (v : 0 ≤ triangle b c p) : Left c a p := by
  have line := aligned a b c p
  have left := mul_nonpos_of_nonneg_of_nonpos v (sub_nonpos.mpr ha)
  have right := mul_nonpos_of_nonneg_of_nonpos u.le (sub_nonpos.mpr hc)
  have pos : 0 ≤ triangle c a p := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hb)
    rw [zero_mul]; omega
  rcases pos.eq_or_lt with zero | strict
  · refine Or.inr ⟨zero.symm,?_⟩
    rw [← zero,zero_mul] at line
    have eq : c.2 = p.2 := by
      rcases hc.eq_or_lt with e | lt
      · exact e
      · have := mul_neg_of_pos_of_neg u (sub_neg.mpr lt)
        omega
    rcases ha.eq_or_lt with same | lt
    · have y : a.2 = c.2 := same.trans eq.symm
      have det : triangle a b c = (a.1-c.1)*(b.2-p.2) := by
        rw [triangle, same, eq]; ring
      have gt : c.1 < a.1 := by
        apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hb).le
        linarith
      exact Or.inr ⟨y.symm,gt⟩
    · exact Or.inl (lt.trans_eq eq.symm)
  · exact Or.inl strict

theorem third_low (h : 0 < triangle a b c) (ha : a.2 ≤ p.2)
    (hb : p.2 < b.2) (hc : c.2 ≤ p.2) : Test a b c p := by
  have no (u : triangle a b p ≤ 0) (v : triangle b c p < 0) : False := by
    have eq := heights a b c p b.2
    rw [sub_self,mul_zero] at eq
    have := mul_neg_of_pos_of_neg h (sub_neg.mpr hb)
    have := mul_pos_of_neg_of_neg v (sub_neg.mpr (ha.trans_lt hb))
    have := mul_nonneg_of_nonpos_of_nonpos u (sub_neg.mpr (hc.trans_lt hb)).le
    omega
  have up : Left a b p ↔ 0 < triangle a b p := by unfold Left tie; omega
  have down : Left b c p ↔ 0 ≤ triangle b c p := by unfold Left tie; omega
  simp only [Test,ray_cons,show ray p [] = false from rfl,Bool.xor_false]
  rw [rising ha hb, falling hc hb, same (a := c) (b := a) (by omega), Bool.xor_false,
    parity, up, down]
  constructor
  · intro eq
    have pos : 0 < triangle a b p := by
      rcases lt_or_ge 0 (triangle a b p) with u|u
      · exact u
      exact (no u (by omega)).elim
    exact ⟨pos,eq.mp pos,missing_low h ha hb hc pos (eq.mp pos)⟩
  · rintro ⟨a,b,_⟩; exact iff_of_true a b

theorem third_high (h : 0 < triangle a b c) (ha : a.2 ≤ p.2)
    (hb : p.2 < b.2) (hc : p.2 < c.2) : Test a b c p := by
  have no (u : triangle a b p ≤ 0) (v : triangle c a p < 0) : False := by
    have eq := heights a b c p a.2
    rw [sub_self,mul_zero] at eq
    have := mul_nonneg h.le (sub_nonneg.mpr ha)
    have := mul_neg_of_neg_of_pos v (sub_pos.mpr (ha.trans_lt hb))
    have := mul_nonpos_of_nonpos_of_nonneg u (sub_pos.mpr (ha.trans_lt hc)).le
    omega
  have up : Left a b p ↔ 0 < triangle a b p := by unfold Left tie; omega
  have down : Left c a p ↔ 0 ≤ triangle c a p := by unfold Left tie; omega
  simp only [Test,ray_cons,show ray p [] = false from rfl,Bool.xor_false]
  rw [rising ha hb, falling ha hc, same (a := b) (b := c) (by omega), Bool.false_xor,
    parity, up, down]
  constructor
  · intro eq
    have pos : 0 < triangle a b p := by
      rcases lt_or_ge 0 (triangle a b p) with u|u
      · exact u
      exact (no u (by omega)).elim
    have other := eq.mp pos
    have strict : 0 < triangle b c p := by
      rcases lt_or_ge 0 (triangle b c p) with t|t
      · exact t
      have := aligned a b c p
      have := mul_nonneg_of_nonpos_of_nonpos t (sub_nonpos.mpr ha)
      have := mul_nonneg other (sub_pos.mpr hb).le
      have := mul_pos pos (sub_pos.mpr hc)
      omega
    exact ⟨pos,.inl strict,other⟩
  · rintro ⟨a,_,c⟩; exact iff_of_true a c

theorem straddle (h : 0 < triangle a b c) (ha : a.2 ≤ p.2) (hb : p.2 < b.2) :
    Test a b c p := by
  rcases le_or_gt c.2 p.2 with hc|hc
  · exact third_low h ha hb hc
  · exact third_high h ha hb hc

theorem Left.nonneg (h : Left a b p) : 0 ≤ triangle a b p := by unfold Left at h; omega

theorem above (h : 0 < triangle a b c) (ha : p.2 < a.2)
    (hb : p.2 < b.2) (hc : p.2 < c.2) : Test a b c p := by
  simp only [Test,ray_cons,show ray p [] = false from rfl,Bool.xor_false]
  rw [same (a := a) (b := b) (by omega),same (a := b) (b := c) (by omega),
    same (a := c) (b := a) (by omega)]
  refine ⟨by simp,fun ⟨u,v,w⟩ => ?_⟩
  have := aligned a b c p
  have := area_sum a b c p
  have := mul_nonneg v.nonneg (show 0 ≤ a.2-p.2-1 by omega)
  have := mul_nonneg w.nonneg (show 0 ≤ b.2-p.2-1 by omega)
  have := mul_nonneg u.nonneg (show 0 ≤ c.2-p.2-1 by omega)
  exfalso
  linarith

theorem under (h : 0 < triangle a b c) (ha : a.2 ≤ p.2)
    (hb : b.2 ≤ p.2) (hc : c.2 < p.2) (pa : p ≠ a) (pb : p ≠ b) :
    Test a b c p := by
  simp only [Test,ray_cons,show ray p [] = false from rfl,Bool.xor_false]
  rw [same (a := a) (b := b) (by omega),same (a := b) (b := c) (by omega),
    same (a := c) (b := a) (by omega)]
  refine ⟨by simp,fun ⟨u,v,w⟩ => ?_⟩
  exfalso
  have line := aligned a b c p
  have l := mul_nonpos_of_nonneg_of_nonpos v.nonneg (sub_nonpos.mpr ha)
  have r := mul_nonpos_of_nonneg_of_nonpos w.nonneg (sub_nonpos.mpr hb)
  rcases u with pos | ⟨zero,side⟩
  · have := mul_neg_of_pos_of_neg pos (sub_neg.mpr hc)
    omega
  rw [zero,zero_mul] at line
  have vpos := lt_of_le_of_ne v.nonneg fun e => pb (vertex (rotated h) e.symm zero)
  have wpos := lt_of_le_of_ne w.nonneg fun e => pa (vertex h zero e.symm)
  have ae : a.2 = p.2 := by
    rcases ha.eq_or_lt with eq|lt
    · exact eq
    have := mul_neg_of_pos_of_neg vpos (sub_neg.mpr lt)
    omega
  have be : b.2 = p.2 := by
    rcases hb.eq_or_lt with eq|lt
    · exact eq
    have := mul_neg_of_pos_of_neg wpos (sub_neg.mpr lt)
    omega
  have dx : 0 < b.1-a.1 := by unfold tie at side; omega
  have neg := mul_neg_of_pos_of_neg dx (sub_neg.mpr hc)
  rw [triangle,ae,be,sub_self,zero_mul,sub_zero] at h
  omega

theorem triangle_test (h : 0 < triangle a b c) (pa : p ≠ a) (pb : p ≠ b) (pc : p ≠ c) :
    Test a b c p := by
  rcases le_or_gt a.2 p.2 with ha|ha
  · rcases le_or_gt b.2 p.2 with hb|hb
    · rcases le_or_gt c.2 p.2 with hc|hc
      · rcases hc.eq_or_lt with ec|lc
        · rcases ha.eq_or_lt with ea|la
          · rcases hb.eq_or_lt with eb|lb
            · simp [triangle,ea,eb,ec] at h
            · exact cycle_test (cycle_test (under (rotated (rotated h)) hc ha lb pc pa))
          · exact cycle_test (under (rotated h) hb hc la pb pc)
        · exact under h ha hb lc pa pb
      · exact cycle_test (straddle (rotated h) hb hc)
    · exact straddle h ha hb
  · rcases le_or_gt c.2 p.2 with hc|hc
    · exact cycle_test (cycle_test (straddle (rotated (rotated h)) hc ha))
    rcases le_or_gt b.2 p.2 with hb|hb
    · exact cycle_test (straddle (rotated h) hb hc)
    · exact above h ha hb hc

end AlgorithmAnalysis.HorizontalRay
