module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Euclidean funnels in a triangle sleeve. The interface to planar
geometry uses rays through a portal, endpoint turns and the order
of wedges along the next portal. No optimality or length inequality
for a competing route is part of the clipping interface. -/
@[expose] public section
noncomputable section
namespace AlgorithmAnalysis.Funnel
open scoped RealInnerProductSpace
open scoped Classical
abbrev Point := EuclideanSpace ℝ (Fin 2)
structure Gate where
  left : Point
  right : Point
def onGate (g : Gate) (p : Point) :=
  ∃ t : ℝ, 0≤t ∧ t≤1 ∧ p=(1-t) • g.left + t • g.right

/-- Gates are listed most recent first. Between successive crossings
a straight segment is feasible by convexity of the supplied triangle. -/
inductive Route (s : Point) : List Gate → Point → ℝ → Prop
  | straight (z : Point) : Route s [] z ‖z-s‖
  | step {l : List Gate} {g : Gate} {p : Point} {a : ℝ}
      (r : Route s l p a) (e : onGate g p) (z : Point) :
      Route s (g::l) z (a + ‖z-p‖)

inductive Tail
  | start (s : Point)
  | turn (p : Tail) (z : Point)

def tip : Tail → Point
  | .start s => s
  | .turn _ z => z

def length : Tail → ℝ
  | .start _ => 0
  | .turn p z => length p + ‖z-tip p‖

def value (p : Tail) (z : Point) := length p + ‖z-tip p‖

def aims (p z u : Point) := ‖u‖ ≤ 1 ∧ ⟪u,z-p⟫ = ‖z-p‖
def turnOK (g : Gate) (p u v : Point) :=
  ⟪v,g.left-p⟫ ≤ ⟪u,g.left-p⟫ ∧ ⟪v,g.right-p⟫ ≤ ⟪u,g.right-p⟫

variable {g : Gate} {s p q z u v : Point} {l : List Gate} {t : Tail} {a : ℝ}

theorem interpolate (h : turnOK g p u v) (b : onGate g q) :
    ⟪v,q-p⟫ ≤ ⟪u,q-p⟫ := by
  obtain ⟨r,x,y,rfl⟩ := b
  obtain ⟨l,k⟩ := h
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right] at *
  linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr y),mul_le_mul_of_nonneg_left k x]

theorem projection (h : ‖u‖ ≤ 1) (x : Point) : ⟪u,x⟫ ≤ ‖x‖ :=
  (real_inner_le_norm u x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

/-- Rays are geometric data. At an endpoint only the projections
on the two endpoints of the previous gate need to be checked. -/
inductive Ray (s : Point) : List Gate → Tail → Point → Point → Prop
  | source {z u : Point} : aims s z u → Ray s [] (.start s) z u
  | through {l : List Gate} {g : Gate} {t : Tail} {p z u : Point} :
      Ray s l t p u → onGate g p → aims p z u → Ray s (g::l) t z u
  | bend {l : List Gate} {g : Gate} {t : Tail} {p z u v : Point} :
      Ray s l t p u → onGate g p → turnOK g p u v → aims p z v →
      Ray s (g::l) (.turn t p) z v

theorem aim (h : Ray s l t z u) : aims (tip t) z u := by
  induction h with
  | source q => exact q
  | bend _ _ _ a _ => exact a
  | @through l g t p z u r e a ih =>
    refine ⟨a.1,le_antisymm (projection a.1 _) ?_⟩
    have x := show ‖z-tip t‖ ≤ ‖z-p‖ + ‖p-tip t‖ by simpa only [dist_eq_norm] using dist_triangle z p (tip t)
    have i := a.2
    have j := ih.2
    simp only [inner_sub_right] at i j ⊢
    linarith [x]

theorem advance (h : Ray s l t p u) (e : aims p z u) :
    value t z = value t p + ‖z-p‖ := by
  have a := (aim h).2
  have b := e.2
  have c := projection e.1 (z-tip t)
  have d := show ‖z-tip t‖ ≤ ‖z-p‖ + ‖p-tip t‖ by simpa only [dist_eq_norm] using dist_triangle z p (tip t)
  simp only [inner_sub_right] at a b c
  unfold value
  linarith

theorem lift_bound (r : Route s (g::l) q a)
    (h : ∀ y b, Route s l y b → value t p + ⟪u,y-p⟫ ≤ b)
    (k : turnOK g p u v) (m : aims p z v) :
    value t p + ‖z-p‖ + ⟪v,q-z⟫ ≤ a := by
  cases r with
  | @step _ _ y b r e _ =>
    have i := h y b r
    have j := interpolate k e
    have d := projection m.1 (q-y)
    have f := m.2
    simp only [inner_sub_right] at i j d f ⊢
    linarith

theorem supported (h : Ray s l t z u) :
    Route s l z (value t z) ∧ ∀ y b, Route s l y b → value t z + ⟪u,y-z⟫ ≤ b := by
  induction h with
  | @source z u q =>
    simp only [value,length,tip,zero_add]
    refine ⟨.straight _,?_⟩
    intro y b r
    cases r
    have i := projection q.1 (y-s)
    have j := q.2
    simp only [inner_sub_right] at i j ⊢
    linarith
  | through r e m ih =>
    rw [advance r m]
    exact ⟨.step ih.1 e _,fun _ _ h => lift_bound h ih.2 ⟨le_rfl,le_rfl⟩ m⟩
  | bend r e k m ih =>
    exact ⟨.step ih.1 e _,fun _ _ h => lift_bound h ih.2 k m⟩

theorem shortest (h : Ray s l t z u) :
    Route s l z (value t z) ∧ ∀ b, Route s l z b → value t z ≤ b := by
  obtain ⟨a,c⟩ := supported h
  exact ⟨a,fun b r => by simpa using c _ _ r⟩


/-- A wedge stores two boundary directions in the geometric model.
The predicate represents their closed sector. A tail is a persistent
pointer, shared by overlapping paths. -/
structure Wedge where
  back : Tail
  cone : Point → Prop

abbrev Fan := List Wedge
def sees (w : Wedge) (p u : Point) := w.cone u ∧ aims (tip w.back) p u
def covers (g : Gate) (F : Fan) := ∀ p, onGate g p → ∃ w∈F, ∃ u, sees w p u
def sound (s : Point) (l : List Gate) (g : Gate) (F : Fan) :=
  ∀ w∈F, ∀ p, onGate g p → ∀ u, sees w p u → Ray s l w.back p u

def seed (s : Point) : Fan := [⟨.start s,fun _ => True⟩]

theorem direction (s z : Point) : ∃ u, aims s z u := by
  by_cases h : z-s=0
  · exact ⟨0,by simp [aims,h]⟩
  have q := norm_pos_iff.mpr h
  refine ⟨‖z-s‖⁻¹ • (z-s),?_,?_⟩
  · rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ q.ne']
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ q.ne',one_mul]

theorem start (s : Point) (g : Gate) : covers g (seed s) ∧ sound s [] g (seed s) := by
  constructor
  · intro p _
    obtain ⟨u,h⟩ := direction s p
    exact ⟨_,List.mem_singleton_self _,u,trivial,h⟩
  intro w e p _ u a
  obtain rfl := List.mem_singleton.mp e
  exact .source a.2

/-- The triangle clipping primitive keeps a consecutive interval of
the fan. Retained rays hit the old gate between apex and target.
A fresh cone originates at an endpoint. These are local geometric
conditions on two adjacent cross sections. -/
def inherited (g h : Gate) (w : Wedge) :=
  ∀ z, onGate h z → ∀ u, sees w z u →
    ∃ p, onGate g p ∧ sees w p u ∧ aims p z u

def fresh (g : Gate) (F : Fan) (w : Wedge) :=
  ∃ a∈F, ∃ p u, (p=g.left ∨ p=g.right) ∧ onGate g p ∧ sees a p u ∧
    w.back = .turn a.back p ∧ ∀ v, w.cone v → turnOK g p u v

structure Edit where
  front : Fan
  keep : Fan
  rear : Fan
  pushL : Fan
  pushR : Fan


def before (e : Edit) := e.front ++ e.keep ++ e.rear
def after (e : Edit) := e.pushL ++ e.keep ++ e.pushR
def pops (e : Edit) := e.front.length + e.rear.length
def pushes (e : Edit) := e.pushL.length + e.pushR.length
def point (g : Gate) (t : ℝ) := (1-t) • g.left + t • g.right
def reaches (g : Gate) (w : Wedge) (t : ℝ) := ∃ u, sees w (point g t) u

/-- A closed sector meets a segment in an interval. Successive cuts
give shared boundary rays. Degenerate pieces need no special case. -/
def interval (g : Gate) (w : Wedge) := ∀ a b, reaches g w a → reaches g w b →
  ∀ t, a ≤ t → t ≤ b → reaches g w t

inductive Tiles (g : Gate) (F : Fan) : ℝ → ℝ → Prop
  | sector {w : Wedge} {a b : ℝ} : w∈F → interval g w →
      reaches g w a → reaches g w b → Tiles g F a b
  | glue {a b c : ℝ} : Tiles g F a b → Tiles g F b c → Tiles g F a c

theorem cover {F : Fan} (d : Tiles g F 0 1) : covers g F := by
  have aux {a b} (h : Tiles g F a b) : ∀ t, a ≤ t → t ≤ b → ∃ w∈F, reaches g w t := by
    induction h with
    | sector i h x y => exact fun t u v => ⟨_,i,h _ _ x y t u v⟩
    | @glue a b c _ _ l r =>
      intro t u v
      exact (le_total t b).elim (l t u) (fun q => r t q v)
  rintro _ ⟨t,u,v,rfl⟩
  exact aux d t u v


structure Clip (g h : Gate) (e : Edit) : Prop where
  left : e.pushL.length ≤ 1
  right : e.pushR.length ≤ 1

  straight : ∀ w∈e.keep, inherited g h w
  corner : ∀ w∈e.pushL++e.pushR, fresh g (before e) w
  pieces : Tiles h (after e) 0 1

variable {h : Gate} {e : Edit} {F : Fan}

theorem update (r : sound s l g (before e)) (c : Clip g h e) :
    sound s (g::l) h (after e) := by
  intro w i z t u b
  by_cases j : w∈e.keep
  · obtain ⟨p,y,q,a⟩ := c.straight w j z t u b
    exact .through (r w (by simp [before,j]) p y u q) y a
  have a : w∈e.pushL++e.pushR := by simpa [after,j] using i
  obtain ⟨v,m,p,d,_,y,q,k,f⟩ := c.corner w a
  have z' := b.2
  rw [k] at z' ⊢
  exact .bend (r v m p y d q) y (f u b.1) z'

/-- A clip tests the deleted wedges and the first survivor at each
end. Two endpoint tests construct the possible new sectors. -/
def tests (e : Edit) := pops e+4
def work (e : Edit) := tests e + pops e + pushes e + (pops e+1)

theorem charge (c : Clip g h e) :
    work e + 3*(after e).length ≤ 13 + 3*(before e).length ∧
    (after e).length ≤ (before e).length+2 := by
  have a := c.left
  have b := c.right
  simp only [work,tests,before,after,pops,pushes,List.length_append] at *
  omega

inductive Sweep (s : Point) : List Gate → Gate → Fan → ℕ → Prop
  | init (g : Gate) : Sweep s [] g (seed s) 0
  | next {l : List Gate} {g h : Gate} {e : Edit} {n : ℕ} :
      Sweep s l g (before e) n → Clip g h e → Sweep s (g::l) h (after e) (n+work e)

theorem invariant {n} (r : Sweep s l g F n) :
    covers g F ∧ sound s l g F ∧ n+3*F.length ≤ 13*l.length+3 := by
  induction r with
  | init g => exact ⟨(start s g).1,(start s g).2,by simp [seed]⟩
  | next _ c ih =>
    refine ⟨cover c.pieces,update ih.2.1 c,?_⟩
    have := (charge c).1
    have := ih.2.2
    rw [List.length_cons]; omega

def visible (z : Point) (w : Wedge) := ∃ u, sees w z u

def answer (F : Fan) (z : Point) :=
  (F.find? (fun w => decide (visible z w))).map Wedge.back

def turns : Tail → ℕ
  | .start _ => 0
  | .turn r _ => turns r+1

theorem output (a : Ray s l t z u) : turns t ≤ l.length := by
  induction a with
  | source => simp [turns]
  | through _ _ _ i => simp; omega
  | bend _ _ _ _ i => simp [turns]; omega

theorem funnel {n} (r : Sweep s l g F n) (a : onGate g z) :
    ∃ t, answer F z = some t ∧ Route s l z (value t z) ∧
      (∀ b, Route s l z b → value t z ≤ b) ∧
      n+F.length+turns t ≤ 14*l.length+3 := by
  obtain ⟨c,v,d⟩ := invariant r
  obtain ⟨w,i,u,b⟩ := c _ a
  unfold answer
  cases E : F.find? (fun w => decide (visible z w)) with
  | none =>
    have m := List.find?_eq_none.mp E w i
    simp [show visible z w from ⟨u,b⟩] at m
  | some x =>
    have m := List.find?_some E
    change decide (visible z x) = true at m
    replace m := of_decide_eq_true m
    obtain ⟨y,f⟩ := m
    have q := v x (List.mem_of_find?_eq_some E) _ a _ f
    obtain ⟨l,k⟩ := shortest q
    exact ⟨_,rfl,l,k,by have := output q; omega⟩


/-- The crossing closest to the target is stored first. Each rule
is the local triangle clip supplied by the planar geometry interface. -/
abbrev Strip := List (Gate × (Fan → Edit))

def build (s : Point) : Strip → Fan
  | [] => seed s
  | (_,clip)::r => after (clip (build s r))

def budget (s : Point) : Strip → ℕ
  | [] => 0
  | (_,clip)::r => budget s r + work (clip (build s r))

def sleeve (s : Point) (last : Gate) : Strip → Prop
  | [] => True
  | (g,clip)::r => sleeve s g r ∧
    before (clip (build s r))=build s r ∧ Clip g last (clip (build s r))

theorem traverse (s : Point) (last : Gate) (r : Strip) (h : sleeve s last r) :
    Sweep s (r.map Prod.fst) last (build s r) (budget s r) := by
  induction r generalizing last with
  | nil => exact .init _
  | cons a r ih =>
    obtain ⟨g,clip⟩ := a
    obtain ⟨l,k,u⟩ := h
    have q := ih g l
    have p : Sweep s (r.map Prod.fst) g (before (clip (build s r))) (budget s r) := by
      rwa [k]
    exact .next p u

theorem solve (s z : Point) (last : Gate) (r : Strip) (h : sleeve s last r)
    (a : onGate last z) :
    ∃ t, answer (build s r) z = some t ∧ Route s (r.map Prod.fst) z (value t z) ∧
      (∀ b, Route s (r.map Prod.fst) z b → value t z ≤ b) ∧
      budget s r+(build s r).length+turns t ≤ 14*r.length+3 := by
  simpa only [List.length_map] using funnel (traverse s last r h) a

end AlgorithmAnalysis.Funnel
